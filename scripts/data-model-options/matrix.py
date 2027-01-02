#!/usr/bin/env python3
"""Record the configuration that cbmc derives from --arch, --os and the
data-model options, read from the __CPROVER_architecture_* symbols.

Usage: matrix.py [path/to/cbmc]; run in a directory with an empty
program empty.i; writes matrix.json."""
import concurrent.futures, itertools, json, re, subprocess, sys
CBMC = sys.argv[1] if len(sys.argv) > 1 else "cbmc"
ARCHES = ["alpha", "arm", "arm64", "armel", "armhf", "hppa", "i386", "ia64",
          "mips", "mips64", "mips64el", "mipsel", "mipsn32", "mipsn32el",
          "powerpc", "ppc64", "ppc64le", "riscv64", "s390", "s390x", "sh4",
          "sparc", "sparc64", "v850", "x32", "x86_64", "loongarch64",
          "emscripten", "none"]
OSES = ["linux", "macos", "windows"]
OPTIONS = ["", "--16", "--32", "--64", "--LP64", "--ILP64", "--LLP64",
           "--ILP32", "--LP32"]

def config(arch, os_, option):
    argv = [CBMC, "--arch", arch, "--os", os_] + ([option] if option else []) \
        + ["--show-symbol-table", "empty.i"]
    out = subprocess.run(argv, capture_output=True, text=True).stdout
    values, symbol = {}, None
    for line in out.splitlines():
        m = re.match(r"Symbol\.+: __CPROVER_architecture_(\w+)$", line)
        if m:
            symbol = m.group(1)
        elif symbol and line.startswith("Value"):
            v = line.split(":", 1)[1].strip()
            v = re.sub(r"^\(__CPROVER_integer\)", "", v).strip('"')
            values[symbol] = v
            symbol = None
    values.pop("word_size", None)
    return (arch, os_, option), values

jobs = list(itertools.product(ARCHES, OSES, OPTIONS))
with concurrent.futures.ThreadPoolExecutor(16) as pool:
    results = dict(pool.map(lambda j: config(*j), jobs))
json.dump({"|".join(k): v for k, v in results.items()}, open("matrix.json", "w"),
          indent=1, sort_keys=True)
print(len(results), "configurations;",
      sum(1 for v in results.values() if not v), "without values")
