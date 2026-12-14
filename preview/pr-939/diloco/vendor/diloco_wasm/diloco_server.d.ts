/* tslint:disable */
/* eslint-disable */

export class BrowserTrainer {
    free(): void;
    [Symbol.dispose](): void;
    apply_patch(patch_bytes: Uint8Array | number[]): number;
    evaluate_val_bpb(val_tokens: Uint16Array | number[], bytes_per_token: number): number;
    export_base_checkpoint(): Uint8Array;
    generate_text(prompt: string, max_new_tokens: number, temperature: number, seed: bigint): string;
    inner_step_count(): number;
    load_base_checkpoint(bytes: Uint8Array | number[]): number;
    constructor(preset: string, seed: bigint);
    param_count(): number;
    restore_base_weights_warm(): void;
    /**
     * Execute `recipe.inner_steps` local steps on `train_tokens` (uint16 LE bytes)
     * and return a JSON summary `{ stats, delta_base64_len }` while storing the
     * latest `int8` delta for upload.
     */
    run_round(step: number, train_tokens: Uint16Array | number[], val_tokens: Uint16Array | number[], recipe_json: string, bytes_per_token: number): Uint8Array;
    streaming_fragments(): number;
}

export type InitInput = RequestInfo | URL | Response | BufferSource | WebAssembly.Module;

export interface InitOutput {
    readonly memory: WebAssembly.Memory;
    readonly __wbg_browsertrainer_free: (a: number, b: number) => void;
    readonly browsertrainer_apply_patch: (a: number, b: number, c: number) => [number, number, number];
    readonly browsertrainer_evaluate_val_bpb: (a: number, b: number, c: number, d: number) => number;
    readonly browsertrainer_export_base_checkpoint: (a: number) => [number, number];
    readonly browsertrainer_generate_text: (a: number, b: number, c: number, d: number, e: number, f: bigint) => [number, number];
    readonly browsertrainer_inner_step_count: (a: number) => number;
    readonly browsertrainer_load_base_checkpoint: (a: number, b: number, c: number) => [number, number, number];
    readonly browsertrainer_new: (a: number, b: number, c: bigint) => [number, number, number];
    readonly browsertrainer_param_count: (a: number) => number;
    readonly browsertrainer_restore_base_weights_warm: (a: number) => [number, number];
    readonly browsertrainer_run_round: (a: number, b: number, c: number, d: number, e: number, f: number, g: number, h: number, i: number) => [number, number, number, number];
    readonly browsertrainer_streaming_fragments: (a: number) => number;
    readonly __wbindgen_externrefs: WebAssembly.Table;
    readonly __wbindgen_malloc: (a: number, b: number) => number;
    readonly __wbindgen_free: (a: number, b: number, c: number) => void;
    readonly __externref_table_dealloc: (a: number) => void;
    readonly __wbindgen_realloc: (a: number, b: number, c: number, d: number) => number;
    readonly __wbindgen_start: () => void;
}

export type SyncInitInput = BufferSource | WebAssembly.Module;

/**
 * Instantiates the given `module`, which can either be bytes or
 * a precompiled `WebAssembly.Module`.
 *
 * @param {{ module: SyncInitInput }} module - Passing `SyncInitInput` directly is deprecated.
 *
 * @returns {InitOutput}
 */
export function initSync(module: { module: SyncInitInput } | SyncInitInput): InitOutput;

/**
 * If `module_or_path` is {RequestInfo} or {URL}, makes a request and
 * for everything else, calls `WebAssembly.instantiate` directly.
 *
 * @param {{ module_or_path: InitInput | Promise<InitInput> }} module_or_path - Passing `InitInput` directly is deprecated.
 *
 * @returns {Promise<InitOutput>}
 */
export default function __wbg_init (module_or_path?: { module_or_path: InitInput | Promise<InitInput> } | InitInput | Promise<InitInput>): Promise<InitOutput>;
