"""Verify distribution hashes, source freeze, public declarations and local links."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
from urllib.parse import unquote, urlsplit

ROOT = Path(__file__).resolve().parent
LOCK = "62bf56640dcff6eee6f3258baeba53e7e39ce20c20c0e7e9c40b8267aad131ff"
AXIOMS = "c0cba6f02ed8e8d0c383ad9012377ef107331ea902b6992e88a28e1aa990d589"
FIGURE = "72776ea2b33b6cb5dc504abeb11146a2f8ea93f28ae5045378a474aa5db4d0a6"


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def digest(blob):
    return hashlib.sha256(blob).hexdigest()


def manifest():
    data = {}
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        m = re.fullmatch(r"([0-9a-f]{64})  ([\w./-]+)", line)
        require(m, line)
        sha, name = m.groups()
        path = ROOT / name
        require(name not in data and name != "SHA256SUMS", name)
        require(ROOT in path.resolve().parents and not path.is_symlink(), name)
        require(digest(path.read_bytes()) == sha, f"hash mismatch in {name}")
        data[name] = sha
    if (ROOT / ".git").exists():
        files = subprocess.check_output(["git", "ls-files", "-z"], cwd=ROOT)
        names = set(files.decode("utf-8").rstrip("\0").split("\0"))
        require(names == set(data) | {"SHA256SUMS"}, "tracked files differ from manifest")
    return data


def verify_freeze(data):
    frozen = {}
    for name, sha in data.items():
        if name.startswith("lean/"):
            n = name[5:]
            if n.endswith(".lean") or n in ("lean-toolchain", "lakefile.toml",
                                             "lake-manifest.json", "axioms.log"):
                frozen[n] = sha
    rows = "".join(f"{frozen[n]}  {n}\n" for n in sorted(frozen))
    require(len(frozen) == 36 and digest(rows.encode()) == LOCK, "proof input freeze")
    require(frozen["axioms.log"] == AXIOMS, "axiom record")
    src = (ROOT / "lean/Audit.lean").read_text(encoding="utf-8")
    names = re.findall(r"^#print axioms (\S+)$", src, re.M)
    log = (ROOT / "lean/axioms.log").read_text(encoding="utf-8").splitlines()
    require(len(log) == len(names) == len(set(names)) == 205, "declaration count")
    for n, row in zip(names, log):
        if row == f"'{n}' does not depend on any axioms":
            continue
        m = re.fullmatch(re.escape(f"'{n}' depends on axioms: ") + r"\[(.+)\]", row)
        require(m and set(m[1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}, n)


def main():
    data = manifest()
    verify_freeze(data)
    require(data["paper/transition.pdf"] == FIGURE, "Figure 1")
    d = ROOT / "reproduction"
    balls = json.loads((d / "balls.json").read_bytes())
    require(balls["scale"] == 10**42 and len(balls["balls"]) == 15, "interval data")
    for n, count in [(233, 1), (256, 11)]:
        centers = {tuple(r["degrees"]) for r in balls["balls"] if r["N"] == n}
        require(len(centers) == count, n)
    grid = json.loads((d / "supplement/grid.json").read_bytes())
    require(grid["replay_sha256"] == data["reproduction/p0.json"], "grid input")
    for name in data:
        p = ROOT / name
        if p.suffix == ".md":
            for url in re.findall(r"\]\(([^)]+)\)", p.read_text(encoding="utf-8")):
                u = urlsplit(url)
                if u.scheme or not u.path:
                    continue
                dst = (p.parent / unquote(u.path)).resolve()
                require(ROOT in dst.parents and dst.exists(), (name, url))
    print(f"PASS {len(data)} hashes, 36 frozen inputs, 205 public declarations and local links")


if __name__ == "__main__":
    main()
