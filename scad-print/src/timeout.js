// An AbortSignal that fires after `ms`, where the runtime has
// AbortSignal.timeout (Workers and Node do).
export function timeout(ms) {
  return typeof AbortSignal?.timeout === 'function' ? AbortSignal.timeout(ms) : undefined;
}
