/** Shows a line with those around it, and marks what is from `from` to `to`. */
export function showLines(
  view: HTMLElement,
  text: string,
  line: number,
  from = 0,
  to = from,
) {
  const lines = text.split("\n");
  const first = Math.max(1, line - 60),
    last = Math.min(lines.length, line + 60);
  let start = lines.slice(0, first - 1).reduce((n, l) => n + l.length + 1, 0);
  view.replaceChildren();
  for (let n = first; n <= last; n++) {
    const source = lines[n - 1] ?? "";
    const code = document.createElement("span"),
      number = document.createElement("i");
    number.textContent = String(n);
    code.classList.toggle("found", n === line);
    code.append(number);
    // The part of this line that is marked.
    const a = Math.max(0, from - start),
      b = Math.min(source.length, to - start);
    if (a < b) {
      const mark = document.createElement("mark");
      mark.textContent = source.slice(a, b);
      code.append(source.slice(0, a), mark, source.slice(b) + "\n");
    } else code.append(source + "\n");
    view.append(code);
    start += source.length + 1;
  }
  view.querySelector(".found")?.scrollIntoView({ block: "center" });
  view
    .querySelector("mark")
    ?.scrollIntoView({ block: "nearest", inline: "nearest" });
}
