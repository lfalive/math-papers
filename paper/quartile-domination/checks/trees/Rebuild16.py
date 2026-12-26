"""Regenerate the arithmetic certificates separately before comparing to the originals."""
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent


def regenerate():
    with TemporaryDirectory(prefix="wow389-tables-") as directory:
        temp = Path(directory)
        for name in ("Gen16.py", "GenBook.py", "Weights16.txt"):
            shutil.copyfile(HERE/name, temp/name)
        for script in ("Gen16.py", "GenBook.py"):
            subprocess.run([sys.executable, "-B", script], cwd=temp, check=True)
        for file in ("Weights389.lean", "Charges389.lean", "Book389.lean"):
            first = (HERE.parents[1]/"lean"/file).read_text(encoding="utf-8-sig")
            second = (temp/file).read_text(encoding="utf-8-sig")
            if first != second:
                raise ValueError(f"Mismatch in {file}")
            print(file, "OK")


if __name__ == "__main__":
    regenerate()
