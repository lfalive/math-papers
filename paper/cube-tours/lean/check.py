"""Check the independent replay of the 577-module d >= 28 cube-tour proof.

This validates the archive, source order and recorded diagnostics.
To execute Lean again, run this script with --replay via lake env.
"""
from hashlib import sha256
from pathlib import Path
import re
import os
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile


BASE = Path(__file__).resolve().parent
SOURCE = BASE / "sources.zip"
REPLAY = BASE / "checks.zip"
SOURCE_SHA = "922fadb75f5be21b2036e77358467613a9033b590526052fdee11b75ebb5f824"
REPLAY_SHA = "4818db39323f91bbb8aa7b1e00ffc9902bb00bf50b6a3f568f2804221ec6a6c0"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def require(condition, location):
    if not condition:
        raise ValueError(location)


def check_archive(z):
    require(z.testzip() is None, z.filename)
    manifest = z.read("SHA256SUMS.txt").decode("utf8").splitlines()
    names = set()
    for line in manifest:
        digest, name = line.split("  ", 1)
        require(name not in names and sha256(z.read(name)).hexdigest() == digest, name)
        names.add(name)
    require(names | {"SHA256SUMS.txt"} == set(z.namelist()), "manifest coverage")
    require(len(names)+1 == len(z.namelist()), "duplicate names")


def compile_sources(z, files):
    version = subprocess.check_output(["lean", "--version"], text=True)
    require("611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in version, version)
    lean = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip()) / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    deps = [str(Path(s).resolve()) for s in os.environ.get("LEAN_PATH", "").split(os.pathsep) if s]
    with TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([tmp, *deps]))
        total = warnings = 0
        for i, rel in enumerate(files, 1):
            src = Path(tmp) / Path(rel).name
            src.write_bytes(z.read(rel))
            out = src.with_suffix(".olean")
            cmd = [str(lean), "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
                   "-o", out.name, src.name]
            proc = subprocess.run(cmd, cwd=tmp, env=env, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT)
            log = proc.stdout.decode("utf8")
            require(proc.returncode == 0 and "error:" not in log, (rel, log))
            entries = re.findall(r"depends on axioms:\s*\[(.*?)\]", log, re.S)
            count = len(entries) + log.count("does not depend on any axioms")
            require(count == len(re.findall(r"(?m)^\s*#print axioms", src.read_text("utf8"))), rel)
            require(all(set(a.split(", ")) <= AXIOMS for a in entries), (rel, entries))
            total += count
            warnings += log.count("warning:")
            print(i, rel, count, flush=True)
        require(total == 807, total)
        for suffix in ("dimension28", "all_ge28", "all_ge28_rpow"):
            target = "TourHigh.exact_cube_tour_" + suffix
            require(f"'{target}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                    in log, target)
        print(f"Fresh build: {len(files)} Lean modules, {total} audits, {warnings} warnings.")


def main():
    require(sha256(SOURCE.read_bytes()).hexdigest() == SOURCE_SHA, SOURCE)
    require(sha256(REPLAY.read_bytes()).hexdigest() == REPLAY_SHA, REPLAY)
    with ZipFile(SOURCE) as z, ZipFile(REPLAY) as logs:
        check_archive(z)
        check_archive(logs)
        files = z.read("source-order.txt").decode("utf8").splitlines()
        require(len(files) == len({Path(f).stem for f in files}) == 577, "source order")
        require({f for f in z.namelist() if f.endswith(".lean")} == set(files), "sources")
        require({Path(f).stem+".log" for f in files} | {"SHA256SUMS.txt"} ==
                set(logs.namelist()), "log coverage")
        n_audits = n_warnings = 0
        for name in files:
            source = z.read(name).decode("utf8")
            output = logs.read(Path(name).stem+".log").decode("utf8")
            require(output.endswith("Lean exit: 0\n") and "error:" not in output, name)
            entries = re.findall(r"depends on axioms:\s*\[(.*?)\]", output, re.S)
            count = len(entries) + output.count("does not depend on any axioms")
            require(count == len(re.findall(r"(?m)^\s*#print axioms", source)), name)
            for entry in entries:
                require(set(entry.split(", ")) <= AXIOMS, (name, entry))
            n_audits += count
            n_warnings += output.count("warning:")
        final = logs.read("ExplicitExactAllAdaptive28.log").decode("utf8")
        for suffix in ["dimension28", "all_ge28", "all_ge28_rpow"]:
            target = "TourHigh.exact_cube_tour_" + suffix
            require(f"'{target}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                    in final, target)
        entry = BASE / "ExplicitExactAllAdaptive28.lean"
        require(entry.read_text("utf8").rstrip() ==
                z.read(files[-1]).decode("utf8").replace("\r\n", "\n").rstrip(), "entry point")
        require(n_audits == 807 and n_warnings == 777, (n_audits, n_warnings))
        if sys.argv[1:] == ["--replay"]:
            compile_sources(z, files)
        elif sys.argv[1:]:
            raise SystemExit("Use no arguments or --replay.")
    print(f"{len(files)} modules, {n_audits} axiom reports, {n_warnings} warnings.")
    print(final.rstrip())


if __name__ == "__main__":
    main()
