package ltxsql

import (
	"database/sql/driver"
	"encoding/hex"
	"errors"
	"fmt"
	"math"
	"strconv"
	"strings"
	"time"
)

// The query protocol takes no bound parameters, so interpolate writes each
// argument into the statement as a SQLite literal. It replaces every `?` that
// sits outside a string, a quoted name, or a comment, and rejects the other
// parameter forms (`?1`, `:name`, `@name`, and `$name`) rather than send a
// statement that SQLite would run with the parameter unbound.
func interpolate(query string, args []driver.NamedValue) (string, error) {
	for _, arg := range args {
		if arg.Name != "" {
			return "", fmt.Errorf("ltxsql: named argument %q: only ? placeholders are supported", arg.Name)
		}
	}
	var out strings.Builder
	next := 0
	for i := 0; i < len(query); {
		c := query[i]
		switch c {
		case '\'', '"', '`':
			end := skipQuoted(query, i, c)
			out.WriteString(query[i:end])
			i = end
		case '[':
			end := strings.IndexByte(query[i:], ']')
			if end < 0 {
				end = len(query) - i - 1
			}
			out.WriteString(query[i : i+end+1])
			i += end + 1
		case '-':
			if i+1 < len(query) && query[i+1] == '-' {
				end := strings.IndexByte(query[i:], '\n')
				if end < 0 {
					end = len(query) - i - 1
				}
				out.WriteString(query[i : i+end+1])
				i += end + 1
				continue
			}
			out.WriteByte(c)
			i++
		case '/':
			if i+1 < len(query) && query[i+1] == '*' {
				end := strings.Index(query[i+2:], "*/")
				if end < 0 {
					out.WriteString(query[i:])
					i = len(query)
					continue
				}
				out.WriteString(query[i : i+2+end+2])
				i += 2 + end + 2
				continue
			}
			out.WriteByte(c)
			i++
		case '?':
			if i+1 < len(query) && query[i+1] >= '0' && query[i+1] <= '9' {
				return "", errors.New("ltxsql: numbered parameters are not supported; write each as a plain ? placeholder")
			}
			if next >= len(args) {
				return "", fmt.Errorf("ltxsql: the statement has more ? placeholders than the %d arguments", len(args))
			}
			lit, err := literal(args[next].Value)
			if err != nil {
				return "", fmt.Errorf("ltxsql: argument %d: %w", next+1, err)
			}
			out.WriteString(lit)
			next++
			i++
		case ':', '@', '$':
			if i+1 < len(query) && isNameByte(query[i+1]) {
				return "", fmt.Errorf("ltxsql: named parameter %q is not supported; write each as a plain ? placeholder", query[i:i+2])
			}
			out.WriteByte(c)
			i++
		default:
			out.WriteByte(c)
			i++
		}
	}
	if next != len(args) {
		return "", fmt.Errorf("ltxsql: the statement has %d ? placeholders and %d arguments", next, len(args))
	}
	return out.String(), nil
}

func isNameByte(b byte) bool {
	return b == '_' || b >= 'a' && b <= 'z' || b >= 'A' && b <= 'Z'
}

// skipQuoted returns the index after the quoted run that starts at start. A
// doubled quote character stays inside the run.
func skipQuoted(s string, start int, quote byte) int {
	for i := start + 1; i < len(s); i++ {
		if s[i] != quote {
			continue
		}
		if i+1 < len(s) && s[i+1] == quote {
			i++
			continue
		}
		return i + 1
	}
	return len(s)
}

// literal returns the SQLite literal for a value that database/sql hands a
// driver: nil, int64, float64, bool, []byte, string, or time.Time.
func literal(v driver.Value) (string, error) {
	switch v := v.(type) {
	case nil:
		return "NULL", nil
	case int64:
		return strconv.FormatInt(v, 10), nil
	case float64:
		if math.IsNaN(v) || math.IsInf(v, 0) {
			return "", fmt.Errorf("%v has no SQLite literal", v)
		}
		s := strconv.FormatFloat(v, 'g', -1, 64)
		if !strings.ContainsAny(s, ".eE") {
			s += ".0"
		}
		return s, nil
	case bool:
		if v {
			return "1", nil
		}
		return "0", nil
	case []byte:
		return "x'" + hex.EncodeToString(v) + "'", nil
	case string:
		return quoteText(v)
	case time.Time:
		return quoteText(v.UTC().Format(time.RFC3339Nano))
	default:
		return "", fmt.Errorf("unsupported argument type %T", v)
	}
}

// quoteText doubles each single quote, which is the only escape that a SQLite
// string literal has. A NUL byte ends the string for some SQLite functions, so
// it is an error instead of a silently shortened value.
func quoteText(s string) (string, error) {
	if strings.IndexByte(s, 0) >= 0 {
		return "", errors.New("a string with a NUL byte can't be sent; pass it as a []byte")
	}
	return "'" + strings.ReplaceAll(s, "'", "''") + "'", nil
}
