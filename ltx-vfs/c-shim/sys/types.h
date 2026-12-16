#ifndef __wasm32__
#include_next <sys/types.h>
#else
#ifndef LTX_WASM_SYS_TYPES_H
#define LTX_WASM_SYS_TYPES_H
#include <stddef.h>
#include <stdint.h>
typedef intptr_t ssize_t;
typedef int64_t off_t;
typedef int pid_t;
#endif
#endif
