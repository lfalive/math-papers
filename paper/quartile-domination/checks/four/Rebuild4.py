"""Rebuild the generated Lean tables in a temporary tree and compare source texts."""
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def rebuild():
    with TemporaryDirectory(prefix="wow389-four-") as workspace:
        out = Path(workspace)/"four"
        older = out.parent/"trees"
        out.mkdir()
        older.mkdir()
        for file in ("GenAnchor.py", "GenProbe.py", "Profiles4.jsonl"):
            shutil.copyfile(HERE/file, out/file)
        for file in ("Gen16.py", "Weights16.txt", "Anchor4.json"):
            shutil.copyfile(HERE.parent/"trees"/file, older/file)
        for script in ("GenAnchor.py", "GenProbe.py"):
            subprocess.run([sys.executable, "-B", script], cwd=out, check=True)
        names = {"AnchorWeights389", "AnchorNum389", "AnchorEdge389", "Bank389"}
        names.update(f"AnchorEdge{d}_389" for d in range(3,12))
        names.update(f"Part{i}_389" for i in range(31))
        if {p.stem for p in out.glob("*.lean")} != names:
            raise RuntimeError("Unexpected list of generated Lean sources")
        for name in sorted(names):
            file = name+".lean"
            expected = (HERE.parents[1]/"lean"/file).read_text(encoding="utf-8-sig")
            actual = (out/file).read_text(encoding="utf-8-sig")
            if expected != actual:
                raise ValueError(f"Mismatch in {file}")
        print(len(names), "regenerated Lean modules OK")


if __name__=="__main__":
    rebuild()
