#!/usr/bin/env python3
"""From matrix.json: where an architecture already has an option's data
model, list what the option still changes."""
import json, collections
m = {tuple(k.split("|")): v for k, v in json.load(open("matrix.json")).items() if v}
OPTS = ["--16", "--32", "--64", "--LP64", "--ILP64", "--LLP64", "--ILP32", "--LP32"]
W = ("int_width", "long_int_width", "pointer_width")
for opt in OPTS:
    noop_ok, changed = [], collections.defaultdict(list)
    for (a, o, op), v in sorted(m.items()):
        if op != opt or a == "none": continue
        base = m[(a, o, "")]
        if tuple(base[f] for f in W) != tuple(v[f] for f in W): continue
        diff = [f"{f} {base[f]}->{v[f]}" for f in v if v[f] != base[f]]
        if diff: changed["; ".join(diff)].append(f"{a}/{o}")
        else: noop_ok.append(f"{a}/{o}")
    print(f"{opt}: already that data model and unchanged: {len(noop_ok)}")
    for d, cases in changed.items():
        print(f"   changed {d}: {cases}")
