"""Compare released sources with archived proofs and diagnostics.

Use --replay via lake env for a clean build in an empty directory.
"""
import argparse
from hashlib import sha256
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from zipfile import ZipFile

HERE = Path(__file__).resolve().parent
ARCHIVES = {"Swing.zip": "3a1441c9fa3eaf1e2594d9ff1559f3032fbacb02ea4223fbfadaef0e91e0a571"}
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def audit(source, log, name):
    require(not re.search(r"warning:|error:|sorryAx|ofReduceBool", log), (name, log[-1200:]))
    groups = re.findall(r"depends on axioms:\s*\[(.*?)\]", log, re.S)
    for group in groups:
        require({s.strip() for s in group.split(",")} <= AXIOMS, (name, group))
    expected = len(re.findall(r"(?m)^\s*#print axioms", source))
    count = len(groups) + log.count("does not depend on any axioms")
    require(count == expected, (name, expected, count))
    return count


def read_sources():
    modules = {}
    audits = 0
    for arc, expected_digest in ARCHIVES.items():
        file = HERE / "checks" / arc
        require(sha256(file.read_bytes()).hexdigest() == expected_digest, arc)
        with ZipFile(file) as z:
            require(z.testzip() is None, arc)
            sums = z.read("SHA256SUMS.txt").decode("utf8").splitlines()
            members = set()
            for line in sums:
                digest, name = line.split()
                require(name not in members and sha256(z.read(name)).hexdigest() == digest, name)
                members.add(name)
            require(members | {"SHA256SUMS.txt"} == set(z.namelist()), "manifest")
            require(len(z.namelist()) == len(members)+1, "duplicate name")
            sources = z.read("source-order.txt").decode("utf8").splitlines()
            require(set(sources) == {x for x in members if x.endswith(".lean")}, "module names")
            for name in sources:
                require(re.fullmatch(r"[A-Za-z0-9_]+\.lean", name) and name not in modules, name)
                # Avoid a top-level module name used by another library.
                local = "FirstTurn.lean" if name == "Turn.lean" else name
                source = (HERE / "lean" / local).read_text("utf8")
                original = z.read(name).decode("utf8").replace("\r\n", "\n")
                if name == "Wide.lean":
                    require(original.count("import Turn\n") == 1, name)
                    original = original.replace("import Turn\n", "import FirstTurn\n")
                if name == "FiniteOrderedLayerCount.lean":
                    original = original.replace("change (A∪B).card+_=_ \n",
                                                "change (A∪B).card+_=_\n")
                require(source.rstrip("\n") == original.rstrip("\n"), (name, "source mismatch"))
                log = z.read(name[:-5] + "-strict.log").decode("utf8")
                require(log.strip().endswith("NATIVE_EXIT=0"), name)
                audits += audit(source, log, name)
                modules[local] = source
    require({s.name for s in (HERE / "lean").glob("*.lean")} == set(modules), "source files")
    print(f"Verified {len(modules)} source files and {audits} axiom reports.")
    return modules


def replay(modules):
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
            cmd = [str(lean), "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true",
                   "-o", src.with_suffix(".olean").name, name]
            run = subprocess.run(cmd, cwd=tmp, env=env, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT)
            log = run.stdout.decode("utf8")
            require(run.returncode == 0, (name, log))
            audits += audit(source, log, name)
            print(name, flush=True)
        print(f"Recompiled {len(modules)} modules with {audits} axiom reports.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", action="store_true")
    if parser.parse_args().replay:
        replay(read_sources())
    else:
        read_sources()
