# Third-party libraries

`third-party/` holds the sources of libraries that CBMC vendors, i.e., keeps
in its repository rather than downloading at build time. This code is not
ours: keep it as close to upstream as possible, so that it can be compared
with upstream and upgraded without reverse-engineering local changes.

## Layout

- `<name>-<version>/` contains the sources of one library. `<version>` names
  the upstream release that the sources are based on; the copyright file
  records the exact upstream commit.
- `copyright.<name>-<version>` records provenance and license in Debian's
  [machine-readable copyright format 1.0](https://www.debian.org/doc/packaging-manuals/copyright-format/1.0/):
  the upstream repository (`Source:`), the exact upstream commit and a list
  of every local modification (`Comment:`), `Files:` paths relative to the
  repository root, and the full license text.
- `.clang-format` disables formatting (`DisableFormat: true`,
  `SortIncludes: Never`) for everything below `third-party/`. clang-format
  itself does not apply the `third-party/` line of the top-level
  `.clang-format-ignore` to the files below that directory, so the ignore
  file alone is not enough.

## Exclusions from CBMC's checks

Vendored code is excluded from

- the formatting check (`check-clang-format`), by the `third-party/` line in
  the top-level `.clang-format-ignore`;
- cpplint, by `--exclude=third-party/*` in `scripts/run_diff.sh`;
- include-what-you-use, by the `^third-party/` filter in
  `.github/workflows/pull-request-check-iwyu.sh`;
- the Doxygen documentation, as `src/doxyfile` does not scan `third-party/`.

Do not edit vendored sources to satisfy these tools.

## Build glue

Build files stay with the code that uses the library, not in `third-party/`.
For miniz, `jbmc/src/miniz/CMakeLists.txt` builds the `miniz` library from
`third-party/miniz-3.0.2/` and puts that directory on the include path of
the targets that link `miniz`; `jbmc/src/miniz/Makefile` compiles the source
from there via `vpath`, and `jbmc/src/java_bytecode/Makefile` adds the
directory to its include path. Consumers include the headers without the
version (`#include <miniz.h>`), so that an upgrade does not touch them.

## Adding or upgrading a library

1. Put the upstream sources in `third-party/<name>-<version>/`, unmodified
   where possible. For an upgrade, rename the old directory in a commit of
   its own before replacing the files, so that `git log --follow` and
   `git blame` can follow the files across the upgrade.
2. Write or update `copyright.<name>-<version>`. Check its list of local
   modifications by regenerating upstream's files at the recorded commit and
   comparing them with the vendored copy.
3. Update the build glue and the documentation that names the directory
   (`AGENTS.md`, the consumer's `README.md`, this file).

## miniz

`miniz-3.0.2/` is the amalgamated form of miniz (`miniz.h`, and `miniz.c`
renamed to `miniz.cpp`). `jbmc/src/java_bytecode/` uses it to read JAR files.
It is based on upstream commit 0c30a001bc3c70770a8742ff00899e662f040c75
(`git describe`: `3.0.2-59-g0c30a00`), i.e., release 3.0.2 plus the upstream
changes up to and including the fix for CVE-2018-12913. The local
modifications are listed in `copyright.miniz-3.0.2`. To compare the vendored
copy with upstream:

```sh
git clone https://github.com/richgel999/miniz.git
cd miniz
git checkout 0c30a001bc3c70770a8742ff00899e662f040c75
cmake -S . -B _build -DAMALGAMATE_SOURCES=ON
diff _build/amalgamation/miniz.h <cbmc>/third-party/miniz-3.0.2/miniz.h
diff _build/amalgamation/miniz.c <cbmc>/third-party/miniz-3.0.2/miniz.cpp
```

Configuring generates the amalgamation; upstream's `amalgamate.sh` also
test-compiles it and packs it into a ZIP file. The only differences are the
local modifications: five `MINIZ_NO_*` configuration macros enabled in
`miniz.h`, and three `#ifndef MINIZ_NO_ARCHIVE_WRITING_APIS` guards in
`miniz.cpp`.
