import re
import sys

allowed = {"propext", "Classical.choice", "Quot.sound"}
text = open(sys.argv[1], encoding="utf-8").read()
lists = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", text)
clean = len(re.findall(r"does not depend on any axioms", text))
used = {name.strip() for entry in lists for name in entry.split(",")}
extra = used - allowed
if extra or not lists:
    sys.exit(f"unexpected axioms: {sorted(extra)}" if extra else "no axiom output found")
print(f"{len(lists) + clean} theorems, axioms used: {sorted(used)}")
