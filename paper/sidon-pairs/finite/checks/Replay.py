"""Inspect the local import closure. Use --replay under lake env to recompile."""
import argparse
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
MODULES = HERE.parent / "lean"
TARGETS = ["RankPenalty","ShiftedCube","JointMoment","MixedSigns","MixedLast","CubeLoss","FourierPhase","SliceHarmonic","SliceExchange","DeletionCount","MomentExtension","Incidence"]
EXPECTED = (12, 62)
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
        source = (MODULES / (name + ".lean")).read_text("utf8")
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


def replay(modules, check=False):
    version = subprocess.check_output(["lean", "--version"], text=True)
    require("611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in version, version)
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    lean = prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    deps = [str(Path(s).resolve()) for s in os.environ.get("LEAN_PATH", "").split(os.pathsep) if s]
    with TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp, *deps]))
        audits = 0
        for name, source in modules.items():
            src = Path(tmp) / name
            src.write_text(source, "utf8", newline="\n")
            cmd = [str(lean), "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                   "-DwarningAsError=true",
                   "-o", src.with_suffix(".olean").name, name]
            run = subprocess.run(cmd, cwd=tmp, env=env, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT)
            log = run.stdout.decode("utf8")
            require(run.returncode == 0, (name, log))
            audits += audit(source, log, name)
            if check:
                checker = lean.with_name('leanchecker' + lean.suffix)
                module = src.stem
                r = subprocess.run([str(checker), "-v", module], cwd=tmp, env=env,
                                   stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                output = r.stdout.decode("utf8")
                require(r.returncode == 0 and f"replaying {module}" in output,
                        (module, output[-1200:]))
            print(name, flush=True)
        print(f"Recompiled {len(modules)} modules with {audits} axiom reports.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true")
    parser.add_argument("--checker", action="store_true", help="also recheck the local modules with leanchecker")
    opts = parser.parse_args()
    if opts.replay or opts.checker:
        replay(read_sources(), check=opts.checker)
    else:
        read_sources()
