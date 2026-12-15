#ifndef __wasm32__
#include_next <stdio.h>
#else
#ifndef LTX_WASM_STDIO_H
#define LTX_WASM_STDIO_H
#include <stdarg.h>
#include <stddef.h>
typedef struct _FILE FILE;
extern FILE *stderr;
extern FILE *stdout;
#define EOF (-1)
int snprintf(char *str, size_t size, const char *format, ...);
int vsnprintf(char *str, size_t size, const char *format, va_list ap);
int fprintf(FILE *stream, const char *format, ...);
int printf(const char *format, ...);
int fflush(FILE *stream);
size_t fwrite(const void *ptr, size_t size, size_t nmemb, FILE *stream);
int fputs(const char *s, FILE *stream);
int fputc(int c, FILE *stream);
#endif
#endif
