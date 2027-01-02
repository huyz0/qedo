# Contributing

## Build and test

You need stable Rust. The tests of proofs also need `z3` on the `PATH` (`.cargo/config.toml` keeps `cargo test` and `cargo run` from downloading it), in the version that [`z3.txt`](crates/qedo-checker/z3.txt) names, because another one can find other proofs and examples. This puts it in a folder of your choice:

```sh
python3 tools/z3/z3.py install ~/.local/bin
```

```sh
cargo test --workspace
cargo test --release -p qedo-checker --test suite golden   # the slow models
cargo clippy --workspace --all-targets -- -D warnings
cargo fmt --all --check
```

[sccache](https://github.com/mozilla/sccache) is optional. It keeps compiled crates, so a new checkout or worktree reuses most of the dependencies instead of compiling them again. Turn it on once for every Rust project on your computer:

```sh
cargo install sccache --locked
```

```toml
# ~/.cargo/config.toml (on Windows, %USERPROFILE%\.cargo\config.toml)
[build]
rustc-wrapper = "sccache"
```

`sccache --show-stats` tells what it reused. It refuses to run where `CARGO_INCREMENTAL=1` is set, so leave that variable out. It is not in the repository's own settings, because then nobody could build Qedo without it. CI uses it through [`.github/actions/rust`](.github/actions/rust/action.yml).

Qedo follows the latest Z3. A nightly job fails when there is a new one, after it has run the proofs with it. Then run `python3 tools/z3/z3.py update`, run the tests, and commit the new list. If a proof is lost, make it work again instead of changing the test.

The other parts have their own instructions: [`web/`](web/README.md), [`web/studio/`](web/studio/README.md), [`libs/go/`](libs/go/README.md) and [`libs/jvm/`](libs/jvm/README.md).

## What a change needs

- **A test that fails without it.** CI changes the lines you touched in small ways and expects a test to fail each time (`cargo mutants`), and at least 95% of lines must be covered.
- **For the checker, a model with a known answer.** `crates/qedo-checker/tests/cases` holds models with their expected output; `UPDATE_GOLDEN=1 cargo test -p qedo-checker --test suite` rewrites it, so read the difference before you commit it. Wrong verdicts go in `tests/suite/soundness.rs`, which checks each with and without symmetry reduction.
- **For the language, the documents too:** [the skill](skills/qedo/SKILL.md) says what works today (its examples are checked in CI), and [the specification](design/qedo-spec-v0.md) says what is meant to.
- A line in [`CHANGELOG.md`](CHANGELOG.md) when users would notice it.

CI runs `qedo fmt --check` on tracked `.qed` files under `examples/` and `skills/qedo/examples/`. Run `target/debug/qedo fmt --write path/to/model.qed` to format one file after building the checker.

By contributing you agree that your work is licensed under both [MIT](LICENSE-MIT) and [Apache-2.0](LICENSE-APACHE).
