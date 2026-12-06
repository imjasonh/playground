//go:build wasip1

package telemetry

// ObserveDisk is a no-op on wasip1 where syscall.Statfs is unavailable.
func ObserveDisk(string) {}
