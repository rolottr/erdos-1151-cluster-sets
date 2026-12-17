"""Populate the ignored build directory from pinned upstream source blobs."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parents[1]
CACHE = ROOT / ".lake"
HART = "c5ecf630e05c25e25c9d65d9e2065139b86ece7a"
LIU = "bbc47020388df1615b4d5e57e08ff5a9f5b21524"
BLOBS = json.loads(Path(__file__).with_name("blobs.json").read_text())

# One-based line, zero-based half-open character offsets. None means end of line.
EDITS = {
    "Erdos1151Formalization/Basic.lean": [
        (1, 0, None, "import Mathlib"),
        (652, 15, 23, "domRestrict"),
        (952, 9, 9, "IsNodeRow, "),
    ],
    "Erdos1151Formalization/Abstract.lean": [(50, 0, None, "  exact hsqrt.const_div_atTop C")],
    "Erdos1151Formalization/Spike.lean": [(3780, 6, 6, "try ")],
    "Erdos1151/PrimitiveCounting.lean": [(136, 31, None, "")],
}


def main():
    repository = CACHE / "liu.git"
    git = ["git", "--git-dir", str(repository)]
    if not repository.exists():
        subprocess.run(["git", "init", "--bare", "-q", repository], check=True)
    if subprocess.run(git + ["cat-file", "-e", LIU], stderr=subprocess.DEVNULL).returncode:
        subprocess.run(git + ["fetch", "--depth=1",
            "https://github.com/peilinliu66-dev/jsp956-erdos1151-formalization", LIU], check=True)

    for project, files in BLOBS.items():
        for path, digest in files.items():
            dest = CACHE / "upstream" / ("Liu" if project == "liu" else "") / path
            if project == "liu":
                data = subprocess.check_output(git + ["show", f"{LIU}:{path}"])
            else:
                blob = CACHE / "blobs" / digest
                if blob.exists():
                    data = blob.read_bytes()
                else:
                    url = (f"https://raw.githubusercontent.com/AllenGrahamHart/FormalConjectures-Bench/"
                           f"{HART}/formalizations/erdos1151/{path}")
                    with urlopen(url) as response:
                        data = response.read()
            actual = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
            if actual != digest:
                raise ValueError(f"Git blob mismatch for {path}")
            if project == "hart":
                blob.parent.mkdir(exist_ok=True)
                blob.write_bytes(data)
            lines = data.decode().splitlines()
            for number, start, end, replacement in EDITS.get(path, []):
                line = lines[number - 1]
                lines[number - 1] = line[:start] + replacement + (line[end:] if end is not None else "")
            code = "\n".join(lines) + "\n"
            if project == "liu":
                code = re.sub(r"^import Erdos1151\.", "import Liu.Erdos1151.", code, flags=re.M)
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_text(code)
    print(f"Verified {sum(map(len, BLOBS.values()))} pinned upstream blobs.")


if __name__ == "__main__":
    main()
