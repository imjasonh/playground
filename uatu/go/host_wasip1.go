//go:build wasip1

package uatu

import "unsafe"

//go:wasmimport uatu draw
func hostDraw(bound uint64) uint64

//go:wasmimport uatu assert
func hostAssert(kind uint32, name unsafe.Pointer, nameLen uint32, ok uint32, detail unsafe.Pointer, detailLen uint32)

func draw(bound uint64) uint64 {
	return hostDraw(bound)
}

func assert(kind uint32, name string, ok bool, detail string) {
	var okBit uint32
	if ok {
		okBit = 1
	}
	hostAssert(kind,
		unsafe.Pointer(unsafe.StringData(name)), uint32(len(name)),
		okBit,
		unsafe.Pointer(unsafe.StringData(detail)), uint32(len(detail)))
}
