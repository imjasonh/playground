#ifndef __wasm32__
#include_next <assert.h>
#else
#ifndef LTX_WASM_ASSERT_H
#define LTX_WASM_ASSERT_H
#define assert(x) ((void)0)
#endif
#endif
