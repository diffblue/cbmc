#!/usr/bin/env python3
"""Summarise matrix.json: fields that each option changes, the documented
equivalences, changes of architecture or OS, and configurations without
the option that give the same result."""
import json, collections
m = {tuple(k.split("|")): v for k, v in json.load(open("matrix.json")).items() if v}
OPTS = ["--16", "--32", "--64", "--LP64", "--ILP64", "--LLP64", "--ILP32", "--LP32"]
WIDTHS = {"int_width", "long_int_width", "pointer_width"}

print("== 1. fields an option changes, other than int, long and pointer width")
for opt in OPTS:
    extra = collections.defaultdict(set)
    for (a, o, op), v in m.items():
        if op != opt: continue
        base = m[(a, o, "")]
        for f in v:
            if v[f] != base[f] and f not in WIDTHS:
                extra[f].add(f"{a}/{o}: {base[f]}->{v[f]}")
    print(opt)
    for f, cases in sorted(extra.items()):
        cs = sorted(cases)
        print(f"   {f}: {len(cs)} cases, e.g. {', '.join(cs[:4])}")

print("\n== 2. shorthand equivalences")
for short, longs in [("--16", ["--LP32"]), ("--32", ["--ILP32"]), ("--64", ["--LP64", "--LLP64"])]:
    for (a, o, op), v in sorted(m.items()):
        if op != short: continue
        eq = [l for l in longs if m.get((a, o, l)) == v]
        if not eq or (short == "--64" and o == "windows" and eq != ["--LLP64"]):
            print(f"   {short} {a}/{o}: equal to {eq or 'none of ' + str(longs)}")
    print(f"   {short}: checked")

print("\n== 3. architecture or OS changed by an option")
changed = collections.defaultdict(list)
for (a, o, op), v in m.items():
    if op and (v["arch"] != m[(a, o, "")]["arch"] or v["os"] != m[(a, o, "")]["os"]):
        changed[op].append(f"{a}/{o}->{v['arch']}/{v['os']}")
for op in OPTS:
    print(f"   {op}: {sorted(changed[op])}")

print("\n== 4. subsumed by an --arch/--os configuration (same OS)")
bases = {(a, o): v for (a, o, op), v in m.items() if op == ""}
def key(v, drop=()):
    return tuple(sorted((f, x) for f, x in v.items() if f not in drop))
for opt in OPTS:
    exact, noarch, none = [], [], []
    for (a, o, op), v in sorted(m.items()):
        if op != opt or a == "none": continue
        same = [ba for (ba, bo), bv in bases.items() if bo == o and ba != "none" and key(bv) == key(v)]
        if same:
            exact.append(f"{a}/{o}={','.join(sorted(same))}")
            continue
        same = [ba for (ba, bo), bv in bases.items() if bo == o and ba != "none" and key(bv, ("arch",)) == key(v, ("arch",))]
        (noarch if same else none).append(f"{a}/{o}" + (f"~{','.join(sorted(same))}" if same else ""))
    print(opt)
    print(f"   identical to a configuration without the option ({len(exact)}): {exact}")
    print(f"   identical except for the arch name ({len(noarch)}): {noarch}")
    print(f"   no equivalent ({len(none)}): {none}")
