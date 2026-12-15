package ltxsql

import (
	"bytes"
	"database/sql/driver"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"math"
	"strconv"
	"strings"
)

// decodeValue turns one JSON value of a query response into a driver.Value.
// Integers beyond ±(2^53 − 1), the reals that JSON can't hold, and blobs travel
// as objects: {"$int": "<decimal>"}, {"$real": "inf" | "-inf" | "nan"}, and
// {"$hex": "<hex>"}.
func decodeValue(raw json.RawMessage) (driver.Value, error) {
	dec := json.NewDecoder(bytes.NewReader(raw))
	dec.UseNumber()
	var v any
	if err := dec.Decode(&v); err != nil {
		return nil, err
	}
	switch v := v.(type) {
	case nil:
		return nil, nil
	case string:
		return v, nil
	case json.Number:
		s := v.String()
		if !strings.ContainsAny(s, ".eE") {
			return strconv.ParseInt(s, 10, 64)
		}
		return strconv.ParseFloat(s, 64)
	case map[string]any:
		return decodeObject(v)
	default:
		return nil, fmt.Errorf("unexpected JSON value %s", raw)
	}
}

func decodeObject(m map[string]any) (driver.Value, error) {
	if s, ok := m["$int"].(string); ok {
		return strconv.ParseInt(s, 10, 64)
	}
	if s, ok := m["$hex"].(string); ok {
		b, err := hex.DecodeString(s)
		if err != nil {
			return nil, err
		}
		if b == nil {
			b = []byte{}
		}
		return b, nil
	}
	if s, ok := m["$real"].(string); ok {
		switch s {
		case "inf":
			return math.Inf(1), nil
		case "-inf":
			return math.Inf(-1), nil
		case "nan":
			return math.NaN(), nil
		}
	}
	return nil, fmt.Errorf("unknown wire value %v", m)
}
