# lean-checker (public test repo)

Remote compile check for draft stages. Push (or run the `check` workflow with a module list) and GitHub builds the
listed modules plus their imports against Mathlib v4.35.0, then reports a per-module verdict: CLEAN only when the
build succeeds with no errors and no `sorryAx`. Full logs are attached to each run as the `logs` artifact.

Edit `CHECK` to change the default list. Sources mirror `harfe/` with `harfe/.work490/real/src` layered on top; `./push-check` syncs, pushes and prints verdicts.
