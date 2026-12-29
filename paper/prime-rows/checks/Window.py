"""Check the short-window proof. Pinned external sources are never redistributed here."""
import argparse
from hashlib import sha1, sha256
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from urllib.request import urlopen

BASE = Path(__file__).resolve().parent.parent
OLD = "Level Capture Dual Primitive Bias Pairs".split()
NEW = "Tiles Capture Adjoint Harmonic Peak Spread All Sieve Shift Vector Projection Dictionary".split()
LOCAL = [*(f"Row{s}.lean" for s in OLD), *(f"Window{s}.lean" for s in NEW)]
BRIDGE = "WindowPublic.lean"
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
VERSION = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"
REV = "62bb1fc67638c8e86f76884d688a0de35b76f608"
REPO = "CGandGameEngineLearner/goldbach-proofs"
ROOT = "Conjectures/Goldbach/"
SHARP = "MontgomeryVaughan1973AdditiveLargeSieveSharp"
# Relative to lean/Conjectures/Goldbach/. Git blob ID and file SHA-256.
PINS = {
    "AnalyticLargeSieve.lean": (
        "b876395909afedb036b799109ca07a4ff94566eb",
        "41463a4e10c3a5fb97ad422fda2c76d69ab6fa1bf1e2ba219b2f104fc91e7f5a"),
    "SelbergSharpLargeSieve.lean": (
        "2724c02cfefdd8b8e777b8b2b913dacc935613e8",
        "812125f9edb826dc903ff0479bae104d8542e4189ecfd6f5d7b5fd08691f922e"),
    SHARP + "/Spacing.lean": (
        "a2c60ef70c715f3c9ae75fb7c3c9f9b5ce28fee9",
        "5a1f75cbc80f63446885abfb803a4db6ddbf9b29e382479814bd1a902734dc0c"),
    SHARP + ".lean": (
        "084a72b6ab33d56c9e73b82e4298e4dc54adb3ec",
        "fe0e2bf91811834f085f5176f254a364aadcee8f851f15ee7bf4f419e2116261"),
}


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def manuscript():
    src = {name: (BASE / "lean" / name).read_bytes() for name in LOCAL}
    src[BRIDGE] = (BASE / "external" / BRIDGE).read_bytes()
    for name, raw in src.items():
        require(not re.search(rb"\b(sorry|admit|axiom|native_decide|bv_decide)\b", raw), name)
    counts = len(src), sum(text.count(b"#print axioms") for text in src.values())
    require(counts == (19, 39), counts)
    print("Local proof declarations:", *counts, flush=True)
    return src


def external(root):
    src = {}
    for name, (blob, digest) in PINS.items():
        key = ROOT + name
        if root is None:
            url = f"https://raw.githubusercontent.com/{REPO}/{REV}/lean/{key}"
            with urlopen(url, timeout=60) as response:
                raw = response.read()
        else:
            raw = (root / key).read_bytes()
        require(sha256(raw).hexdigest() == digest, f"SHA-256 mismatch: {key}")
        tag = f"blob {len(raw)}\0".encode()
        require(sha1(tag + raw).hexdigest() == blob, f"Git blob mismatch: {key}")
        src[key] = raw
    print("Verified four external files at", REV, flush=True)
    return src


def audit(name, text, log):
    require("warning:" not in log and "error:" not in log, (name, log[-1600:]))
    groups = re.findall(r"depends on axioms:\s*\[(.*?)\]", log, re.S)
    n = len(groups) + log.count("does not depend on any axioms")
    require(n == text.count(b"#print axioms") and n > 0, (name, n))
    for row in groups:
        require({v.strip() for v in row.split(",")} <= AXIOMS, (name, row))
    return n


def replay(local, other, check_kernel):
    version = subprocess.check_output(["lean", "--version"], text=True)
    require(VERSION in version, version)
    prefix = Path(subprocess.check_output(["lean", "--print-prefix"], text=True).strip())
    lean = prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    deps = [str(Path(p).resolve()) for p in os.getenv("LEAN_PATH", "").split(os.pathsep) if p]
    src = {name: local[name] for name in LOCAL}
    if other:
        src.update(other)
        src[BRIDGE] = local[BRIDGE]
    with TemporaryDirectory(prefix="prime-row-proof-") as wd:
        env = dict(os.environ, LEAN_PATH=os.pathsep.join([wd, *deps]))

        def run(*opts):
            result = subprocess.run([str(lean), "-j1", "-M6500", *opts], cwd=wd, env=env,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=900)
            log = result.stdout.decode("utf8", errors="replace")
            require(result.returncode == 0, (opts, result.returncode, log[-1800:]))
            return log

        audits = 0
        for name, text in src.items():
            path = Path(wd) / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(text)
            print("Compiling", name, flush=True)
            opts = []
            if name in local:
                opts = ["-DautoImplicit=false", "-DrelaxedAutoImplicit=false", "-DwarningAsError=true"]
            log = run(*opts, "-o", name[:-5] + ".olean", name)
            if name in local:
                audits += audit(name, text, log)
            elif log.strip():
                print(log.strip(), flush=True)

        if check_kernel:
            for name in src:
                mod = name[:-5].replace("/", ".")
                # Use one exact module at a time, including modules that have descendants.
                script = ('import LeanChecker\nopen Lean\n#eval show IO Unit from do\n'
                          f'  let name := "{mod}"\n  replayFromImports name.toName\n'
                          '  IO.println ("replayed " ++ name)\n')
                (Path(wd) / "ReplayOne.lean").write_bytes(script.encode())
                log = run("ReplayOne.lean")
                require("replayed " + mod in log, (name, log[-1000:]))
                print("Replayed", mod, flush=True)
    print("Modules compiled:", len(src), "Local axiom reports:", audits)
    if other:
        require(audits == 39, audits)
        print("Verified PrimeRows.Amplifier.universal including the additive large sieve.")
    else:
        print("Local part only. The dictionary theorem assumes Sharp.")
        print("For the unconditional result choose --fetch or --upstream DIR with --replay.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--upstream", type=Path, help="lean/ directory at the pinned revision, LF files")
    group.add_argument("--fetch", action="store_true", help="read four pinned files from GitHub")
    parser.add_argument("--replay", action="store_true", help="compile in a temporary directory")
    parser.add_argument("--kernel", action="store_true", help="also run LeanChecker for each module")
    args = parser.parse_args()
    data = manuscript()
    deps = external(args.upstream) if args.fetch or args.upstream else {}
    if args.replay or args.kernel:
        replay(data, deps, args.kernel)
