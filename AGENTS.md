# Working on Qedo

Qedo is a formal modeling language with a checker, a prover and an editor. The [README](README.md) says what is where.

Read [CONTRIBUTING.md](CONTRIBUTING.md) before you change code: how to build and test, and what a change needs. To write or change a `.qed` model, read [the skill](skills/qedo/SKILL.md) first. The syntax is new, so do not guess it.

## Make it portable

What we build must work for users of every coding agent, not only Claude Code. This covers features, skills, instruction files, setup steps and docs.

- Prefer the shared formats: `AGENTS.md` for instructions, the [Agent Skills](https://agentskills.io) format for skills, MCP for tools, and plain commands for setup.
- Where the docs show a step for one agent, show it for the other common agents too, or in a form that works for all.
- If something works with one agent only, say so in the docs.

In this repository, instructions go in this file. `CLAUDE.md` and `GEMINI.md` only import it: `CLAUDE.md` for the versions and sessions of Claude Code that don't read `AGENTS.md` themselves, and `GEMINI.md` for Gemini CLI.
