declare module "*.qed" {
  const source: string;
  export default source;
}
declare module "*.wasm?binary" {
  const bytes: Uint8Array<ArrayBuffer>;
  export default bytes;
}
declare module "*.wasm?gzip" {
  const bytes: Uint8Array<ArrayBuffer>;
  export default bytes;
}
declare const WORKER_SOURCE: string;
declare const SOURCE_FINDER: string;
declare module "z3-solver/build/z3-built.js" {
  export default function init(options: { wasmBinary: ArrayBuffer }): Promise<{
    _Z3_mk_config(): number;
    _Z3_mk_context(config: number): number;
    _set_noop_error_handler(context: number): void;
    _Z3_eval_smtlib2_string(context: number, script: number): number;
    _Z3_del_context(context: number): void;
    _Z3_del_config(config: number): void;
    _malloc(size: number): number;
    _free(pointer: number): void;
    HEAPU8: Uint8Array;
    UTF8ToString(pointer: number): string;
  }>;
}
