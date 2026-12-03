package good

import "fmt"

type s struct{}

func (s) String() string { return "" }

// Compile-time interface check uses var_declaration, not assignment_statement.
var _ fmt.Stringer = s{}

func helper() (int, error) { return 0, nil }

func f(_ int) {
	// Ignoring a call's return value is fine.
	_ = s{}.String()
	_, _ = helper()

	// Normal variable use is fine.
	x := 1
	y := x + 1
	_ = fmt.Sprint(y)
}
