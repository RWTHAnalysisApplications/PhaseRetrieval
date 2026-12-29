# Contributing to PhaseRetrieval

Contributions are welcome: new results, generalizations of existing ones, shorter proofs, and
fixes to the documentation. This file describes how to propose a change.

## Questions and ideas

For a question, a bug or a result you would like to see formalized, open an
[issue](https://github.com/RWTHAnalysisApplications/PhaseRetrieval/issues). If you plan a larger
addition, an issue with the intended statements is a good way to agree on definitions and
placement before any proof is written.

For open-ended conversations about what to add and how to structure the library, there is also a
[Zulip chat](https://prlean.zulipchat.com/join/alv7jrvyjuhc7d4ygzho6y5w/). It is meant to make
discussion easier and does not replace issues and pull requests, which remain the place for
concrete proposals and changes.

## Proposing a change

Changes are made through pull requests against the `main` branch.

1. Fork the repository.
2. Make your change on a branch with a descriptive name.
3. Check locally that the library builds:

   ```bash
   lake exe cache get
   lake build
   ```

4. Open a pull request. Describe what the change adds or fixes; for a new result, state it in
   words and name the main declarations.

The same build runs automatically on every pull request. A maintainer will review the change and
may ask for adjustments before merging.

## What a pull request should satisfy

- **It builds without errors or warnings.** This includes the linters that run during
  `lake build`.
- **No `sorry` and no custom axioms.** Every statement is proved from Lean's standard axioms.
- **It follows [STYLE.md](STYLE.md)** for names, documentation and code layout. The style follows
  Mathlib's conventions with a few additions.
- **Every public declaration has a doc-comment,** and every file starts with a module docstring
  and the copyright header used in the other files, with your name among the authors.
- **Lean files do not cite the literature.** If your contribution formalizes a published result,
  add the source to the reference list in the [README](README.md).
- **New files are imported in [`PhaseRetrieval.lean`](PhaseRetrieval.lean),** which imports every
  module of the library.
- **Reuse what exists.** Check the library, Mathlib and BanLat for a definition or lemma before
  adding a new one.

It is also good practice to run the additional linter that checks, among other things, for
unused arguments and ineffective `simp` lemmas:

```bash
lake exe runLinter PhaseRetrieval
```

Please do not change the Lean toolchain or the dependency versions as part of an unrelated pull
request.

## Commit messages

We follow the [Conventional Commits](https://www.conventionalcommits.org/en/v1.0.0/)
specification, for example `feat: add …`, `fix: …`, `docs: …` or `refactor: …`. Following it in
your pull request is appreciated.

## Working with coding agents

The library is developed with the help of LLM coding agents, and contributions prepared this way
are welcome. The instructions the agents work under are in [AGENTS.md](AGENTS.md). Whoever opens
the pull request is responsible for its content: please check that the statements say what you
intend before submitting.

## License

By contributing you agree that your contribution is released under the
[Apache 2.0 license](LICENSE) of the project.
