"""Per-module verdict from logs/<Mod>.log: CLEAN only if the build succeeded, no error, no sorryAx."""
import pathlib, re, sys
std = {"propext", "Classical.choice", "Quot.sound"}
rows, bad = [], 0
for mod in sys.argv[1:]:
    log = pathlib.Path(f"logs/{mod}.log").read_text(errors="replace")
    ok = pathlib.Path(f"logs/{mod}.ok").exists()
    errs = len(re.findall(rf"(?m)^error: {mod}\.lean:", log)) + len(re.findall(rf"(?m)^{mod}\.lean:\d+:\d+: error", log))
    own = re.findall(rf"(?m)^info: {mod}\.lean:\d+:\d+: '(.*?)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", log)
    sorry = sum(1 for _, ax in own if "sorryAx" in ax)
    foreign = sum(1 for _, ax in own if ax and not {a.strip() for a in ax.split(",")} <= std | {"sorryAx"})
    verdict = "CLEAN" if ok and errs == 0 and sorry == 0 and foreign == 0 else "FAIL"
    bad += verdict != "CLEAN"
    first = next((l for l in log.splitlines() if "error" in l), "")
    rows.append(f"| `{mod}` | **{verdict}** | {len(own)} | {sorry} | {errs} | {first[:120].replace('|','/')} |")
out = "| Module | Verdict | Audited | sorryAx | Errors | First error |\n|---|---|---|---|---|---|\n" + "\n".join(rows)
print(out)
summary = pathlib.Path(__import__("os").environ.get("GITHUB_STEP_SUMMARY", "/dev/null"))
summary.open("a").write(out + "\n")
sys.exit(1 if bad else 0)
