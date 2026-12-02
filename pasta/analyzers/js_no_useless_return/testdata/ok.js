function use(value) { return value }

function usefulRet() { use(1); return 2 }

function earlyRet(x) { if (!x) { use(1); return } use(2) }
