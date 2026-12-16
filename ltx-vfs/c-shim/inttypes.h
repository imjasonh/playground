#ifndef __wasm32__
#include_next <inttypes.h>
#else
#ifndef LTX_WASM_INTTYPES_H
#define LTX_WASM_INTTYPES_H
#include <stdint.h>
#define PRId64 "lld"
#define PRIu64 "llu"
#define PRIx64 "llx"
#endif
#endif
