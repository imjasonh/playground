package ltxsql

import (
	"encoding/json"
	"math"
	"reflect"
	"testing"
)

func nanValue() float64 { return math.NaN() }

func TestDecodeValue(t *testing.T) {
	tests := []struct {
		raw  string
		want any
	}{
		{`null`, nil},
		{`"text"`, "text"},
		{`42`, int64(42)},
		{`-9007199254740991`, int64(-9007199254740991)},
		{`1.5`, 1.5},
		{`2e3`, 2000.0},
		{`{"$int":"9223372036854775807"}`, int64(math.MaxInt64)},
		{`{"$hex":"00ff"}`, []byte{0, 0xff}},
		{`{"$hex":""}`, []byte{}},
		{`{"$real":"inf"}`, math.Inf(1)},
		{`{"$real":"-inf"}`, math.Inf(-1)},
	}
	for _, tt := range tests {
		got, err := decodeValue(json.RawMessage(tt.raw))
		if err != nil {
			t.Fatalf("%s: %v", tt.raw, err)
		}
		if !reflect.DeepEqual(got, tt.want) {
			t.Errorf("%s: got %#v, want %#v", tt.raw, got, tt.want)
		}
	}
	nan, err := decodeValue(json.RawMessage(`{"$real":"nan"}`))
	if err != nil || !math.IsNaN(nan.(float64)) {
		t.Errorf("nan: got %v, %v", nan, err)
	}
	for _, bad := range []string{`true`, `[1]`, `{"$other":1}`, `{"$hex":"zz"}`} {
		if _, err := decodeValue(json.RawMessage(bad)); err == nil {
			t.Errorf("%s: want an error", bad)
		}
	}
}
