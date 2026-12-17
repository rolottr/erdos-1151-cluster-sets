"""Require one standard-axiom report for each exported proof declaration."""
from pathlib import Path
import re

names = set()
for file in Path("Erdos1151").glob("*.lean"):
    code = file.read_text()
    namespace = re.search(r"^namespace (\S+)", code, re.M)[1]
    names.update(namespace + "." + name for name in
                 re.findall(r"^(?:lemma|theorem) (\w+)", code, re.M))

log = Path(".lake/axioms.log").read_text()
reports = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
seen = {name for name, _ in reports}
seen.update(re.findall(r"'([^']+)' does not depend on any axioms", log))
if seen != names:
    raise ValueError(f"Audit declaration mismatch: {seen ^ names}")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, axioms in reports:
    if set(axioms.split(", ")) - allowed:
        raise ValueError(f"Unexpected axiom for {name}: {axioms}")
for directory in (Path("Erdos1151"), Path(".lake/upstream")):
    for source in directory.rglob("*.lean"):
        if re.search(r"\b(?:sorry|admit|native_decide)\b", source.read_text()):
            raise ValueError(f"Forbidden proof placeholder or tactic in {source}")
print(f"Checked axiom dependencies of {len(names)} public theorems.")
