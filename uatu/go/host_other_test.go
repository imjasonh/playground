//go:build !wasip1

package uatu

import (
	"slices"
	"testing"
)

func TestParseChoices(t *testing.T) {
	got, err := parseChoices("# uatu draws of TestX\n600\n\n 7 \n")
	if err != nil {
		t.Fatal(err)
	}
	if want := []uint64{600, 7}; !slices.Equal(got, want) {
		t.Errorf("parseChoices = %v, want %v", got, want)
	}
	if _, err := parseChoices("x\n"); err == nil {
		t.Error("parseChoices(\"x\") succeeded, want an error")
	}
}
