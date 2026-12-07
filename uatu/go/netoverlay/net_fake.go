//go:build wasip1

package net

import (
	"context"
	"io"
	"os"
	"runtime"
	"strconv"
	"sync"
	"syscall"
	"time"
	"unsafe"
)

//go:wasmimport uatu net_listen
func uatuNetListen(addrPtr *byte, addrLen int32) int32

//go:wasmimport uatu net_accept
func uatuNetAccept(lid int32) int32

//go:wasmimport uatu net_connect
func uatuNetConnect(addrPtr *byte, addrLen int32) int32

//go:wasmimport uatu net_read
func uatuNetRead(cid int32, bufPtr *byte, bufLen int32) int32

//go:wasmimport uatu net_write
func uatuNetWrite(cid int32, bufPtr *byte, bufLen int32) int32

//go:wasmimport uatu net_shutdown
func uatuNetShutdown(cid int32, how int32) int32

//go:wasmimport uatu net_close
func uatuNetClose(handle int32) int32

//go:wasmimport uatu net_local_addr
func uatuNetLocalAddr(handle int32, bufPtr *byte, bufLen int32) int32

//go:wasmimport uatu net_peer_addr
func uatuNetPeerAddr(handle int32, bufPtr *byte, bufLen int32) int32

const (
	uatuErrAgain       = -11
	uatuErrPipe        = -32
	uatuErrAddrInUse   = -98
	uatuErrConnReset   = -104
	uatuErrConnRefused = -111
	uatuErrHostUnreach = -113
)

func uatuErrToError(op string, code int32) error {
	switch code {
	case uatuErrAgain:
		return syscall.EAGAIN
	case uatuErrPipe:
		return syscall.EPIPE
	case uatuErrAddrInUse:
		return syscall.EADDRINUSE
	case uatuErrConnReset:
		return syscall.ECONNRESET
	case uatuErrConnRefused:
		return syscall.ECONNREFUSED
	case uatuErrHostUnreach:
		return syscall.EHOSTUNREACH
	default:
		return os.NewSyscallError(op, syscall.EINVAL)
	}
}

func uatuBytesPtr(b []byte) (*byte, int32) {
	if len(b) == 0 {
		return nil, 0
	}
	return unsafe.SliceData(b), int32(len(b))
}

func parseHostPortToAddr(network, s string) Addr {
	if network == "unix" || network == "unixgram" || network == "unixpacket" {
		return &UnixAddr{Name: s, Net: network}
	}
	host, portStr, err := SplitHostPort(s)
	if err != nil {
		return &TCPAddr{IP: IPv4(127, 0, 0, 1)}
	}
	port, _ := strconv.Atoi(portStr)
	ip := ParseIP(host)
	if ip == nil {
		ip = IPv4(127, 0, 0, 1)
	}
	return &TCPAddr{IP: ip, Port: port}
}

func uatuGetLocalAddr(network string, handle int32) Addr {
	var buf [128]byte
	n := uatuNetLocalAddr(handle, &buf[0], int32(len(buf)))
	if n <= 0 {
		return &TCPAddr{IP: IPv4(127, 0, 0, 1)}
	}
	return parseHostPortToAddr(network, string(buf[:n]))
}

func uatuGetPeerAddr(network string, handle int32) Addr {
	var buf [128]byte
	n := uatuNetPeerAddr(handle, &buf[0], int32(len(buf)))
	if n <= 0 {
		return &TCPAddr{IP: IPv4(127, 0, 0, 1)}
	}
	return parseHostPortToAddr(network, string(buf[:n]))
}

type fakeNetFD struct {
	fd     *netFD
	handle int32

	mu            sync.Mutex
	closed        bool
	readDeadline  time.Time
	writeDeadline time.Time
}

func sysSocket(family, sotype, proto int) (int, error) {
	return 0, syscall.ENOSYS
}

func socket(ctx context.Context, network string, family, sotype, proto int, ipv6only bool, laddr, raddr sockaddr, ctrlCtxFn func(context.Context, string, string, syscall.RawConn) error) (*netFD, error) {
	if raddr != nil && ctrlCtxFn != nil {
		return nil, os.NewSyscallError("socket", syscall.ENOTSUP)
	}
	fd := &netFD{
		family: family,
		sotype: sotype,
		net:    network,
	}
	ffd := &fakeNetFD{fd: fd}
	fd.fakeNetFD = ffd

	if raddr == nil {
		addrStr := ":0"
		if laddr != nil {
			addrStr = laddr.String()
		}
		ab := []byte(addrStr)
		ptr, ln := uatuBytesPtr(ab)
		h := uatuNetListen(ptr, ln)
		runtime.KeepAlive(ab)
		if h < 0 {
			return nil, uatuErrToError("listen", h)
		}
		ffd.handle = h
		fd.setAddr(uatuGetLocalAddr(network, h), nil)
		return fd, nil
	}

	if err := ctx.Err(); err != nil {
		return nil, mapErr(err)
	}
	addrStr := raddr.String()
	ab := []byte(addrStr)
	ptr, ln := uatuBytesPtr(ab)
	h := uatuNetConnect(ptr, ln)
	runtime.KeepAlive(ab)
	if h < 0 {
		return nil, uatuErrToError("connect", h)
	}
	ffd.handle = h
	fd.isConnected = true
	fd.setAddr(uatuGetLocalAddr(network, h), uatuGetPeerAddr(network, h))
	return fd, nil
}

func (ffd *fakeNetFD) accept(laddr Addr) (*netFD, error) {
	for {
		ffd.mu.Lock()
		closed := ffd.closed
		dl := ffd.readDeadline
		h := ffd.handle
		ffd.mu.Unlock()
		if closed {
			return nil, ErrClosed
		}
		if !dl.IsZero() && !time.Now().Before(dl) {
			return nil, os.ErrDeadlineExceeded
		}
		ch := uatuNetAccept(h)
		if ch > 0 {
			nfd := &netFD{
				family:      ffd.fd.family,
				sotype:      ffd.fd.sotype,
				net:         ffd.fd.net,
				isConnected: true,
			}
			nfd.fakeNetFD = &fakeNetFD{fd: nfd, handle: ch}
			nfd.setAddr(uatuGetLocalAddr(nfd.net, ch), uatuGetPeerAddr(nfd.net, ch))
			return nfd, nil
		}
		if ch == uatuErrAgain {
			time.Sleep(time.Millisecond)
			continue
		}
		return nil, uatuErrToError("accept", ch)
	}
}

func (ffd *fakeNetFD) Read(p []byte) (int, error) {
	if len(p) == 0 {
		return 0, nil
	}
	for {
		ffd.mu.Lock()
		closed := ffd.closed
		dl := ffd.readDeadline
		h := ffd.handle
		ffd.mu.Unlock()
		if closed {
			return 0, ErrClosed
		}
		if !dl.IsZero() && !time.Now().Before(dl) {
			return 0, os.ErrDeadlineExceeded
		}
		ptr, ln := uatuBytesPtr(p)
		n := uatuNetRead(h, ptr, ln)
		runtime.KeepAlive(p)
		if n > 0 {
			return int(n), nil
		}
		if n == 0 {
			return 0, io.EOF
		}
		if n == uatuErrAgain {
			time.Sleep(time.Millisecond)
			continue
		}
		return 0, uatuErrToError("read", n)
	}
}

func (ffd *fakeNetFD) Write(p []byte) (int, error) {
	total := 0
	for total < len(p) {
		ffd.mu.Lock()
		closed := ffd.closed
		dl := ffd.writeDeadline
		h := ffd.handle
		ffd.mu.Unlock()
		if closed {
			return total, ErrClosed
		}
		if !dl.IsZero() && !time.Now().Before(dl) {
			return total, os.ErrDeadlineExceeded
		}
		rem := p[total:]
		ptr, ln := uatuBytesPtr(rem)
		n := uatuNetWrite(h, ptr, ln)
		runtime.KeepAlive(rem)
		if n > 0 {
			total += int(n)
			continue
		}
		if n == uatuErrAgain {
			time.Sleep(time.Millisecond)
			continue
		}
		return total, uatuErrToError("write", n)
	}
	return total, nil
}

func (ffd *fakeNetFD) Close() error {
	ffd.mu.Lock()
	if ffd.closed {
		ffd.mu.Unlock()
		return nil
	}
	ffd.closed = true
	h := ffd.handle
	ffd.mu.Unlock()
	if h > 0 {
		uatuNetClose(h)
	}
	return nil
}

func (ffd *fakeNetFD) closeRead() error {
	ffd.mu.Lock()
	h := ffd.handle
	ffd.mu.Unlock()
	if h > 0 {
		uatuNetShutdown(h, 1)
	}
	return nil
}

func (ffd *fakeNetFD) closeWrite() error {
	ffd.mu.Lock()
	h := ffd.handle
	ffd.mu.Unlock()
	if h > 0 {
		uatuNetShutdown(h, 2)
	}
	return nil
}

func (ffd *fakeNetFD) SetDeadline(t time.Time) error {
	ffd.mu.Lock()
	ffd.readDeadline = t
	ffd.writeDeadline = t
	ffd.mu.Unlock()
	return nil
}

func (ffd *fakeNetFD) SetReadDeadline(t time.Time) error {
	ffd.mu.Lock()
	ffd.readDeadline = t
	ffd.mu.Unlock()
	return nil
}

func (ffd *fakeNetFD) SetWriteDeadline(t time.Time) error {
	ffd.mu.Lock()
	ffd.writeDeadline = t
	ffd.mu.Unlock()
	return nil
}

func (ffd *fakeNetFD) readFrom(p []byte) (int, syscall.Sockaddr, error) {
	return 0, nil, syscall.ENOSYS
}
func (ffd *fakeNetFD) readFromInet4(p []byte, sa *syscall.SockaddrInet4) (int, error) {
	return 0, syscall.ENOSYS
}
func (ffd *fakeNetFD) readFromInet6(p []byte, sa *syscall.SockaddrInet6) (int, error) {
	return 0, syscall.ENOSYS
}
func (ffd *fakeNetFD) readMsg(p, oob []byte, flags int) (int, int, int, syscall.Sockaddr, error) {
	return 0, 0, 0, nil, syscall.ENOSYS
}
func (ffd *fakeNetFD) readMsgInet4(p, oob []byte, flags int, sa *syscall.SockaddrInet4) (int, int, int, error) {
	return 0, 0, 0, syscall.ENOSYS
}
func (ffd *fakeNetFD) readMsgInet6(p, oob []byte, flags int, sa *syscall.SockaddrInet6) (int, int, int, error) {
	return 0, 0, 0, syscall.ENOSYS
}
func (ffd *fakeNetFD) writeMsg(p, oob []byte, sa syscall.Sockaddr) (int, int, error) {
	return 0, 0, syscall.ENOSYS
}
func (ffd *fakeNetFD) writeMsgInet4(p, oob []byte, sa4 *syscall.SockaddrInet4) (int, int, error) {
	return 0, 0, syscall.ENOSYS
}
func (ffd *fakeNetFD) writeMsgInet6(p, oob []byte, sa6 *syscall.SockaddrInet6) (int, int, error) {
	return 0, 0, syscall.ENOSYS
}
func (ffd *fakeNetFD) writeTo(p []byte, sa syscall.Sockaddr) (int, error) {
	return 0, syscall.ENOSYS
}
func (ffd *fakeNetFD) writeToInet4(p []byte, sa *syscall.SockaddrInet4) (int, error) {
	return 0, syscall.ENOSYS
}
func (ffd *fakeNetFD) writeToInet6(p []byte, sa *syscall.SockaddrInet6) (int, error) {
	return 0, syscall.ENOSYS
}
func (ffd *fakeNetFD) dup() (*os.File, error)         { return nil, syscall.ENOSYS }
func (ffd *fakeNetFD) setReadBuffer(bytes int) error  { return nil }
func (ffd *fakeNetFD) setWriteBuffer(bytes int) error { return nil }
func (ffd *fakeNetFD) setLinger(sec int) error        { return nil }
