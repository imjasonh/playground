package bad

func f(param int) {
	var dead int
	dead++
	_ = dead // want "blank assignment `_ = dead`"

	_ = param // want "blank assignment `_ = param`"

	x := 42
	_ = x // want "blank assignment `_ = x`"

	a, b, c := 1, 2, 3
	_, _, _ = a, b, c // want "blank assignment `_, _, _ = a, b, c`"
}
