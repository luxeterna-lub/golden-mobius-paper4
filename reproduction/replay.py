"""Replay in a scratch directory, comparing complete files with pinned references."""
from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess
import sys
import tempfile

BASE = Path(__file__).resolve().parent
LINUX = sys.platform.startswith("linux")
FIGURE = "72776ea2b33b6cb5dc504abeb11146a2f8ea93f28ae5045378a474aa5db4d0a6"


def check(data, reference):
    digest = hashlib.sha256(data).hexdigest()
    if data != reference.read_bytes():
        raise ArithmeticError(f"{reference.name} differs, computed SHA-256 {digest}")
    print("MATCH", reference.name, digest, flush=True)


def main():
    ref = BASE / "ubuntu-24.04" if LINUX else BASE
    print("Reference", ref.name, "optimization", sys.flags.optimize, flush=True)
    with tempfile.TemporaryDirectory() as wd:
        d = Path(wd)
        for name in ("p0.py", "fixed.py", "certify.py", "exact_checks.py", "figure.py",
                     "p0.json", "fixed.json"):
            shutil.copyfile(BASE / name, d / name)
        env = dict(os.environ, MPLCONFIGDIR=str(d / "mpl"), PYTHONDONTWRITEBYTECODE="1")
        if LINUX:
            env.update(OPENBLAS_NUM_THREADS="1", OPENBLAS_CORETYPE="Nehalem",
                       NPY_DISABLE_CPU_FEATURES="AVX,FMA3,AVX2,AVX512F",
                       GLIBC_TUNABLES="glibc.cpu.hwcaps=-AVX,-AVX2,-FMA,-AVX512F")

        def run(script):
            flags = ["-O"] if sys.flags.optimize else []
            return subprocess.check_output([sys.executable, *flags, script], env=env, cwd=d)

        print(run("exact_checks.py").decode().strip())
        run("certify.py")
        check((d / "balls.json").read_bytes(), BASE / "balls.json")
        p0 = run("p0.py").replace(b"\r\n", b"\n")
        check(p0, ref / "p0.json")
        (d / "p0.json").write_bytes(p0)
        run("fixed.py")
        fixed = (d / "fixed.json").read_bytes()
        check(fixed, ref / "fixed.json")

        def endpoints(blob):
            data = json.loads(blob)
            last = str(data["frozen_steps"])
            return [(r["label"], r["N"], r["first_bitwise_stop"],
                     r["checkpoints"][last]["degrees"]) for r in data["rows"]]

        results = endpoints(fixed)
        if len(results) != 15 or results != endpoints((BASE / "fixed.json").read_bytes()):
            raise ArithmeticError("cross-platform endpoints or stopping steps differ")
        run("certify.py")
        check((d / "balls.json").read_bytes(), BASE / "balls.json")
        run("figure.py")
        image = (d / "transition.pdf").read_bytes()
        check(image, BASE.parent / "paper" / "transition.pdf")
        if hashlib.sha256(image).hexdigest() != FIGURE:
            raise ArithmeticError("unexpected figure")
        print("PASS all 15 endpoints, two interval checks and Figure 1")


if __name__ == "__main__":
    main()
