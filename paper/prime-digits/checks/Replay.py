"""Inspect the local import closure. Use --replay under lake env to recompile."""
import argparse
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
MODULES = (HERE,)
TARGETS = ["ChenCharge", "ChenScale", "CommonFactor", "DigitRule", "DigitConstruction", "DigitCompact", "EarlyCount", "NestedPeriods", "TwinPeriods", "ClassSupply", "BorrowTree", "BorrowTail"]
EXPECTED = (12, 34)
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def read_sources():
    result = {}

    def read(name):
        if name + ".lean" in result or name.split(".")[0] in {"Mathlib", "Init", "Batteries", "Std", "Lean"}:
            return
        require(re.fullmatch(r"[A-Za-z0-9_]+", name), name)
        files = [d / (name + ".lean") for d in MODULES if (d / (name + ".lean")).is_file()]
        require(len(files) == 1, name)
        source = files[0].read_text("utf8")
        require(not re.search(r"\b(?:sorry|admit|axiom|native_decide|bv_decide)\b", source), name)
        for dep in re.findall(r"^(?:public )?import (\S+)", source, re.M):
            read(dep)
        result[name + ".lean"] = source

    for root in TARGETS:
        read(root)
    counts = len(result), sum(s.count("#print axioms") for s in result.values())
    require(counts == EXPECTED, counts)
    print("Source declarations:", counts[0], "modules and", counts[1], "axiom reports.")
    return result


def audit(source, log, name):
    require(not re.search(r"warning:|error:|sorryAx|ofReduceBool", log), (name, log[-1200:]))
    groups = re.findall(r"depends on axioms:\s*\[(.*?)\]", log, re.S)
    for group in groups:
        require({s.strip() for s in group.split(",")} <= AXIOMS, (name, group))
    expected = source.count("#print axioms")
    count = len(groups) + log.count("does not depend on any axioms")
    require(count == expected, (name, expected, count))
    return count


def replay(modules, kernel):
    version = subprocess.check_output(["lean", "--version"], text=True)
    require("611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in version, version)
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    lean = prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    deps = [str(Path(s).resolve()) for s in os.environ.get("LEAN_PATH", "").split(os.pathsep) if s]
    with TemporaryDirectory(prefix="prime-digits-") as tmp:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp, *deps]))
        audits = 0
        for name, source in modules.items():
            src = Path(tmp) / name
            src.write_text(source, "utf8", newline="\n")
            cmd = [str(lean), "-j1", "-s131072", "-DmaxHeartbeats=4000000",
                   "-DmaxSynthPendingDepth=3", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                   "-DwarningAsError=true",
                   "-o", src.with_suffix(".olean").name, name]
            run = subprocess.run(cmd, cwd=tmp, env=env, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT)
            log = run.stdout.decode("utf8")
            require(run.returncode == 0, (name, log))
            audits += audit(source, log, name)
            print(name, flush=True)
        if kernel:
            for name in modules:
                key = name[:-5]
                replay_file = Path(tmp) / "ReplayOne.lean"
                text = ('import LeanChecker\nopen Lean\n#eval show IO Unit from do\n'
                        f'  let key := "{key}"\n'
                        '  replayFromImports key.toName\n'
                        '  IO.println ("replayed " ++ key)\n')
                replay_file.write_bytes(text.encode())
                result = subprocess.run([str(lean), "-j1", replay_file.name],
                                        cwd=tmp, env=env, stdout=subprocess.PIPE,
                                        stderr=subprocess.STDOUT)
                log = result.stdout.decode("utf8")
                require(result.returncode == 0 and "replayed " + key in log, (key, log))
                print("Replayed", key, flush=True)
        print(f"Recompiled {len(modules)} modules with {audits} axiom reports.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--replay", action="store_true", help="build in a clean directory")
    parser.add_argument("--kernel", action="store_true", help="include exact-module kernel replay")
    args = parser.parse_args()
    sources = read_sources()
    if args.replay or args.kernel:
        replay(sources, args.kernel)
