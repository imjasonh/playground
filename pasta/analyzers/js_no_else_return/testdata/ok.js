function noElse(x) { if (x) { return 1 } return 2 }
function nestedCallback(x, xs) { if (x) { xs.map(() => { return 1 }) } else { return 2 } }
function conditionalReturn(x, y) { if (x) { if (y) return 1; z() } else { w() } }
