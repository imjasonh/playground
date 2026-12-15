#ifndef __wasm32__
#include_next <errno.h>
#else
#ifndef LTX_WASM_ERRNO_H
#define LTX_WASM_ERRNO_H
extern int *__ltx_errno_location(void);
#define errno (*__ltx_errno_location())
#define ENOENT 2
#define EIO 5
#define ENOMEM 12
#define EACCES 13
#define EBUSY 16
#define EINVAL 22
#define ERANGE 34
#endif
#endif
