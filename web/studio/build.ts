import { build, type Plugin } from "esbuild";
import { gzipSync } from "node:zlib";
import { readFileSync, writeFileSync, mkdirSync } from "node:fs";

// Most visits never need the source finder, so it stays compressed until then.
const compressed: Plugin = {
  name: "gzip",
  setup(bundler) {
    bundler.onLoad(
      { filter: /\.wasm$/, namespace: "file" },
      ({ path, suffix }) =>
        suffix === "?gzip"
          ? {
              contents: gzipSync(readFileSync(path), { level: 9 }),
              loader: "binary",
            }
          : undefined,
    );
  },
};

const bundle = async (entry: string) => {
  const result = (
    await build({
      entryPoints: [entry],
      write: false,
      external: ["worker_threads", "fs", "path", "crypto", "os"],
      bundle: true,
      minify: true,
      format: entry === "main.ts" ? "esm" : "iife",
      loader: { ".qed": "text", ".wasm": "binary", ".woff2": "dataurl" },
      plugins: [compressed],
      define: { "import.meta.url": '"file:///unused"' },
    })
  ).outputFiles[0];
  if (!result) throw Error("No bundle for " + entry);
  return result.text;
};

const license = readFileSync("node_modules/z3-solver/LICENSE.txt", "utf8");
const page = readFileSync("index.html", "utf8").replace(
  "</head>",
  () => "<!-- " + license + " -->\n</head>",
);
const worker = await bundle("worker.ts");
const finder = await bundle("sources-worker.ts");
const css = await bundle("style.css");
const script = (await bundle("main.ts"))
  .replaceAll("WORKER_SOURCE", () => JSON.stringify(worker))
  .replaceAll("SOURCE_FINDER", () => JSON.stringify(finder));
mkdirSync("dist", { recursive: true });
writeFileSync(
  "dist/index.html",
  page
    .replace("</head>", () => "<style>" + css + "</style></head>")
    .replace(
      "</body>",
      () =>
        "<script>(async () => {" +
        script.replaceAll("</script", "<\\/script") +
        "})();</script></body>",
    ),
);
