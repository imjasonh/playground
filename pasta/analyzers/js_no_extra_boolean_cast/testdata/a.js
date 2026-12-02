function extraBang(x) { if (!!x) return 1 } // want "redundant double negation in boolean context"
function extraBangTernary(x) { return !!x ? 1 : 0 } // want "redundant double negation in boolean context"
function extraBool(x) { if (Boolean(x)) return 1 } // want "redundant Boolean() cast in boolean context"
function extraBoolTernary(x) { return Boolean(x) ? 1 : 0 } // want "redundant Boolean() cast in boolean context"
