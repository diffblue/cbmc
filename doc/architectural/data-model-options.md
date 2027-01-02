# Data-model options: documentation, behaviour and replacements

This note checks, for each of the options `--16`, `--32`, `--64`,
`--LP64`, `--ILP64`, `--LLP64`, `--ILP32` and `--LP32`, whether the
help text and the man pages describe what the implementation does, and
whether a configuration with `--arch` and `--os` (or a preset such as
`--i386-linux`) describes the same target better. It prepares a
decision on deprecating them.

Evidence: cbmc built with gcc 13.3.0 from develop at `ef4fd991bb`
with #9739 applied (on x86, a change of pointer width selects i386 or
x86_64), run on x86_64 Linux. Numbers of combinations refer to that
revision. Section 8 records what changed with the fixes of section 7
(#9744 and #9740) applied as well.

## 1. Summary

- **The documentation understates what the options change.** It says
  they "set width of int, long and pointers". They also reset char
  signedness, the width of `long double`, and the width and signedness
  of `wchar_t` to fixed values (section 3). As a result:
  - `--32` and `--ILP32` leave unchanged only 2 of the 38 measured
    combinations whose architecture is already ILP32 (i386 on Linux and
    macOS). On arm Linux they make `char` and `wchar_t` signed and
    `long double` 96 bits.
  - `--64` and `--LP64` leave unchanged 14 of 30 LP64 combinations. On
    arm64, ppc64, ppc64le, riscv64 and s390x Linux they make `char`
    signed, and on arm64 Linux `wchar_t` as well. On arm64 macOS they
    make `long double` 128 bits.
  - `--LLP64` on Windows x64, the LLP64 platform, makes `wchar_t` 32
    bits.
- **Outside x86 the architecture keeps its macros.** For example,
  `--32` on ppc64 keeps `__powerpc64__`, and on mips64 it keeps
  `_MIPS_SZPTR=64`. The result is a combination that no compiler
  produces.
- **"On Windows" refers to the host.** `--64` depends on the host
  that CBMC runs on, not on `--os`.
- **goto-cc accepts the options, but its preprocessor does not see
  them.** With `goto-cc --32`, the program sees `_LP64` and
  `__x86_64__` while the goto binary records i386 with 32-bit pointers.
- **Only two kinds of result are consistent:**
  - the option has no effect, because the architecture already has
    that data model and the default properties;
  - the result equals an existing configuration: `--32` on x86_64
    Linux or macOS equals `--arch i386`, and `--64` on i386 or x32
    Linux or macOS equals `--arch x86_64`.
- **Some data models have no architecture in CBMC.** ILP64 and LP32
  (`--16`) match none, and LLP64 matches no architecture other than
  Windows x64.

Recommendation (section 6): deprecate all eight options in favour of
`--arch`/`--os` and the presets, and remove them in a later major
version.

## 2. What the documentation says

- **Help text** (`HELP_CONFIG_PLATFORM` in `src/util/config.h`, the
  same in all tools that use it):
  - `--LP64`, `--ILP64`, `--LLP64`, `--ILP32`, `--LP32`: "set width of
    int, long and pointers, but don't override default architecture and
    operating system, except that a change of pointer width selects
    i386 or x86_64 on i386, x32 and x86_64".
  - `--16`, `--32`, `--64`: "equivalent to --LP32, --ILP32, --LP64 (on
    Windows: --LLP64)".
- **Man pages:** the same text in `doc/man/cbmc.1`,
  `goto-analyzer.1`, `jbmc.1` and `janalyzer.1`. The effect on Java
  programs was not examined here.
- **CPROVER manual** (`doc/cprover-manual/goto-cc.md`): "The
  word-width can be set with `--16`, `--32`, `--64`", given there among
  the "command-line arguments [that] can be passed to the CPROVER
  tools".

## 3. What the implementation does

Each option calls one setter (`configt::ansi_ct::set_16` to
`set_LP32` in `src/util/config.cpp`):

- `set_16` calls `set_LP32`, and `set_32` calls `set_ILP32`.
- `set_64` calls `set_LLP64` if CBMC was compiled for Windows
  (`#ifdef _WIN32`) and `set_LP64` otherwise.

Every setter assigns all of the following fields, not only `int`, `long`
and pointers:

| setter | int | long | pointer | long double | char unsigned | wchar_t | memory operand |
|---|---:|---:|---:|---:|:---:|---|---:|
| LP64  | 32 | 64 | 64 | 128 | no | 32, signed | 4 |
| ILP64 | 64 | 64 | 64 | 64  | no | 32, signed | 8 |
| LLP64 | 32 | 32 | 64 | 64  | no | 32, signed | 4 |
| ILP32 | 32 | 32 | 32 | 96  | no | 32, signed | 4 |
| LP32  | 16 | 32 | 32 | 64  | no | 32, signed | 2 |

All setters also set `bool`, `char`, `short`, `long long`, `float` and
`double` to 8, 8, 16, 64, 32 and 64 bits, and `alignment` to 1. No
architecture in CBMC differs from these values, so those fields never
changed in the measurements.

`configt::set` applies these settings in this order:

1. the architecture's `set_arch_spec_*`;
2. the adjustments for the operating system
   (`configt::set_os_arch_overrides`): LLP64 for x86_64 Windows and a
   16-bit unsigned `wchar_t` for all Windows targets, a signed `char`
   and `wchar_t` and a 64-bit `long double` for Arm on macOS, and
   adjustments for Arm on NetBSD and OpenBSD and for PowerPC on
   FreeBSD;
3. the data-model option (`set_data_model` in `configt::set`), which
   overwrites both of the above;
4. on i386, x32 and x86_64, if the pointer width changed, the
   architecture gcc's `-m32`/`-m64` selects, followed by steps 2 and 3
   again.

The macros of the architecture (`arch_defines`) therefore change only
on x86. Elsewhere they stay those of the original architecture, for
example `__aarch64__` (`set_arch_spec_arm`), `__powerpc64__`
(`set_arch_spec_power`), `__s390x__` (`set_arch_spec_s390x`),
`__arch64__` (`set_arch_spec_sparc`), and `_MIPS_SZPTR` with the
pointer width at the time the architecture was set
(`set_arch_spec_mips`).

## 4. Method

For every value of `--arch` (29, including `none`), `--os linux`,
`macos` and `windows`, and each option or none, cbmc ran
`--show-symbol-table` on an empty `.i` file. That is 783 runs. Each run
recorded the values of the `__CPROVER_architecture_*` symbols: widths,
signedness, endianness, alignment, the order in which function
arguments are evaluated, `arch` and `os`.

135 combinations abort with an invariant failure and are excluded. They
combine `--os windows`, whose default Visual Studio flavour CBMC does not
support for these architectures, with emscripten, hppa, loongarch64,
the mips variants, s390, s390x, sh4, sparc, sparc64 or x32 (the
`UNREACHABLE` in the Visual Studio case of their `set_arch_spec_*`).
That leaves 648 runs.

For each option and each architecture/OS pair, the analysis then asked
three questions:

- Which fields differ from the run without the option?
- Is the result identical to the run of some architecture without the
  option, on the same OS?
- Is it identical except for the architecture name?

The scripts are in `scripts/data-model-options/`: `matrix.py` runs
cbmc and writes `matrix.json`, `analyse.py` and `noop.py` summarise it.
Run them in that directory, which contains `empty.i`, as
`./matrix.py <path to cbmc> && ./analyse.py && ./noop.py`.

## 5. Findings per option

**`--16`**
- `--16` equals `--LP32` in every measured combination, as
  documented.
- The name suggests a 16-bit target, but only `int` is 16 bits;
  pointers are 32 bits. So "word-width" in the manual misleads.
- Common 16-bit targets such as msp430 or avr have 16-bit pointers as
  well, which `--16` does not model. (This is from general knowledge,
  not checked here.)
- `--16` is not identical to any configuration without the option, and
  CBMC has no LP32 architecture.

**`--32` and `--ILP32`**
- `--32` equals `--ILP32` everywhere, as documented.
- **Identical to an existing configuration:** on x86_64 Linux and
  macOS, the result is identical to `--arch i386` (`--i386-linux`,
  `--i386-macos`).
- **Not identical on Windows:** `--winx64 --32` gives a 32-bit signed
  `wchar_t` and a 96-bit `long double`, whereas `--win32` gives a
  16-bit unsigned `wchar_t` and a 64-bit `long double`.
- **Where the architecture is already ILP32, the option should have no
  effect:**

  | combination | changes |
  |---|---|
  | i386 Linux and macOS | none (the only 2 unchanged of 38) |
  | arm, armel, armhf on Linux | `char` and `wchar_t` signed, `long double` 64→96 |
  | powerpc, s390 | `char` signed, `long double` 128→96 |
  | arm, armel, armhf on macOS; mips, mipsel, mipsn32, mipsn32el, hppa, sh4, v850 | `long double` 64→96 |
  | x32, sparc, emscripten | `long double` 128→96 |
  | Windows (i386, v850, arm, powerpc) | additionally a 32-bit signed `wchar_t` |

- **Elsewhere the result is a hybrid.** On 17 combinations it is
  identical to i386 except for the architecture name: i386's
  properties, with the original architecture's macros. These are x32
  on Linux and macOS and 15 architectures on macOS (alpha, arm64,
  ppc64le, riscv64, loongarch64 and others). On the other 48
  combinations nothing matches: the big-endian ones, Windows, and on
  Linux the architectures that keep an order of evaluating function
  arguments other than i386's.
- **Better-defined models** are the 32-bit architectures:
  - `--arch armhf`, `armel` or `arm` for arm64;
  - `powerpc` for ppc64;
  - `mips` or `mipsn32` for mips64;
  - `sparc` for sparc64;
  - `s390` for s390x;
  - `x32` for the ILP32 ABI of x86_64.

  Their properties differ from what `--32` produces, for example
  unsigned `char` on powerpc.

**`--64` and `--LP64`**
- `--64` equals `--LP64` in all combinations measured on this Linux
  host, including the 13 Windows ones. "On Windows: `--LLP64`" holds
  only for a Windows host, by `#ifdef _WIN32`; this was not run on
  Windows.
- For a Windows target on a Linux host, `--winx64 --64` gives a 64-bit
  `long`, which is wrong for Windows.
- **Identical to an existing configuration:**
  - on i386 and x32 Linux and macOS, the result is `--arch x86_64`;
  - on alpha, ia64, loongarch64, mips64, mips64el, sparc64 and x86_64
    (Linux and macOS), the option has no effect.
- **Changes where the architecture is already LP64:**
  - `char` becomes signed on arm64 Linux, ppc64, ppc64le, riscv64 and
    s390x (Linux and macOS), and `wchar_t` on arm64 Linux;
  - `long double` becomes 128 bits on arm64 macOS;
  - on Windows, `wchar_t` changes as well.
- **Better-defined models** for 32-bit architectures are their 64-bit
  counterparts (`arm64`, `ppc64`, `mips64`, `sparc64`, `s390x`), and
  `--winx64` for Windows.

**`--LLP64`**
- `--LLP64` is never identical to any configuration without the option.
- On x86_64 Windows, `--winx64 --LLP64` differs from `--winx64` in
  `wchar_t` (32 signed instead of 16 unsigned).
- Its model is `--winx64`.
- A separate defect, outside the options: `--arch arm64 --os windows`
  gives a 64-bit `long` and an unsigned `char`, because the Windows
  adjustment applies LLP64 only to x86_64 (`set_os_arch_overrides`).
  Microsoft documents Windows on ARM64 as LLP64 with a signed `char` by
  default. That comes from Microsoft's documentation and was not
  checked here.

**`--ILP64`**
- `--ILP64` is never identical to any configuration without the option.
- No architecture in CBMC is ILP64.
- It also sets the memory operand size to 8 bytes.

**`--LP32`**: as `--16`.

**Parts of the documentation that do hold:**
- The operating system never changes.
- The architecture changes only in the documented x86 cases: x86_64 to
  i386 for 32-bit pointers, and i386 or x32 to x86_64 for 64-bit
  pointers.

**goto-cc**
- goto-cc accepts `--32`, but runs the native gcc without `-m32`.
- With `goto-cc --32`, a test program saw `_LP64` and `__x86_64__`,
  while the goto binary records i386 with 32-bit `long` and pointers.
  A `_Static_assert(sizeof(long) == __SIZEOF_LONG__)` fails.
- With `goto-cc -m32`, both agree.

**Use in the test suite**
- 13 CORE test descriptions in 12 tests of `regression/cbmc` use
  `--16`, `--32` or `--64`; so do 2 KNOWNBUG tests there and 7 FUTURE
  tests in `regression/cbmc-with-incr`.
- No test uses the five explicit options.
- Promotion4 (`--16`) checks 16-bit `int` with a `.i` file. The others
  fix the pointer width regardless of the host.

## 6. Recommendation

Deprecate all eight options. In the deprecation release, a warning
should name the replacement:

| option | replacement |
|---|---|
| `--32`, `--ILP32` | `--arch i386`, `--i386-linux`, `--i386-macos` or `--win32`; for other targets, their 32-bit architecture (`armhf`, `powerpc`, `mips`, `sparc`, `s390`, `x32`) |
| `--64`, `--LP64` | `--arch x86_64` or `--winx64`; for other targets, their 64-bit architecture |
| `--LLP64` | `--winx64` |
| `--16`, `--LP32` | `--arch msp430` (16-bit `int` and pointers), `--arch msp430x` (LP32), `--arch avr` (section 10) |
| `--ILP64` | `--arch cray-t3e` (section 10) |

Remove the options in a later major version, for example 7.0.

Before removal, the 12 CORE tests need another way to fix the pointer
width. `--arch i386` and `--arch x86_64` work where the host can
preprocess for x86. On arm64 hosts, such as the macOS runners, tests
that include system headers may need preprocessed `.i` inputs. This
was not checked.

If the options are kept instead, they should do what the documentation
says:

- change only the widths of `int`, `long` and pointers (and the memory
  operand size that derives from `int`), keeping the architecture's and
  the operating system's other properties;
- make `--64` follow `--os` rather than the host;
- pass `-m32` and `-m64` from goto-cc's own options to the native
  compiler.

The macros of 64-bit architectures other than x86 would still not
match.

## 7. Other findings

- **Help text:** the `--arch` help omits `loongarch64` and
  `emscripten`, which `configt::set_arch` supports. Fixed in #9740.
- **Visual Studio flavour:** combined with mips, s390, sparc and other
  architectures it does not support, it aborts with an invariant
  failure rather than an error message (the `UNREACHABLE` of the
  Visual Studio case in nine `set_arch_spec_*` functions). Fixed in
  #9744: these combinations are now reported as invalid user input
  for `--arch`.
- **Windows on arm and arm64** (section 5, `--LLP64`): fixed in
  #9744. Every Windows target with 64-bit pointers is now LLP64,
  and `char` is signed on all Windows targets.

## 8. After the fixes

The measurements were repeated with a build of #9745, which contains
#9739, #9744 and #9740; the architectures that #9745 adds are not
part of the measurement. Only Windows targets changed:

- **`--64` and `--LP64`:** the Windows targets with 64-bit pointers are
  now LLP64 without the option, so they no longer count as already
  LP64. The option leaves 14 of the remaining 24 LP64 combinations
  unchanged; the changes on arm64, ppc64, ppc64le, riscv64, s390x and
  arm64 macOS are as before. On those Windows targets, `--64` now
  changes `long` from 32 to 64 bits.
- **`--LLP64`:** the 7 Windows targets with 64-bit pointers (alpha,
  arm64, ia64, ppc64, ppc64le, riscv64 and x86_64) are already LLP64,
  and on all 7 the option changes `wchar_t` to 32 bits, signed.
- **`--32` and `--ILP32`:** still 2 of 38 unchanged. On arm, armel,
  armhf and powerpc Windows the option no longer changes `char`, since
  Windows `char` is now signed. On all 32-bit Windows targets (also
  i386 and v850) it still changes `long double` (64 to 96 bits) and
  `wchar_t`.
- **Combinations that abort:** the 135 combinations of section 4 now
  end with that error message instead of an invariant failure.

## 9. Platforms with LP32, ILP64 or a 16-bit int

These were looked up to decide whether a real architecture could
replace `--16`, `--LP32` and `--ILP64`. Type sizes are in bits.

**ILP64.** The Cray C/C++ Reference Manual (004-2179-001), Table 9-1
([archived copy](https://web.archive.org/web/20131016001801/http:/docs.cray.com/books/004-2179-001/html-004-2179-001/rvc5mrwh.html)),
gives 64-bit `int`, `long` and pointers both for the Cray vector
systems (UNICOS) and for the massively parallel ones (UNICOS/mk, such
as the T3E). On the vector systems `short` is also stored in 64 bits,
a model also called SILP64; on the parallel systems it is 32 bits.
Plain `char` is unsigned and `wchar_t` has 64 bits. These systems are
historical. HAL Computer Systems' port of Solaris to SPARC64 is also
often cited as ILP64; no primary source was found for it.

**LP32.**
- **m68k with GCC's `-mshort`.** The
  [GCC M680x0 options](https://gcc.gnu.org/onlinedocs/gcc/M680x0-Options.html)
  make `int` 16 bits wide with this option, while m68k pointers stay 32
  bits. clang 18 targets m68k but rejects `-mshort`.
- **MSP430X with the large data model.** The
  [MSP430 EABI (SLAA534A)](https://www.ti.com/lit/an/slaa534a/slaa534a.pdf),
  Tables 2-1 and 2-2, gives 16-bit `int`, 32-bit `long`, and data
  pointers of 20 bits stored in 32 bits. GCC selects this model with
  `-mlarge`
  ([MSP430 options](https://gcc.gnu.org/onlinedocs/gcc/MSP430-Options.html)).
- 16-bit Windows and the MS-DOS large memory model are the usual
  examples; no primary source was found for their type sizes.

**16-bit `int`.**

| target | int | long | pointer | double | plain char | sources |
|---|---:|---:|---:|---:|---|---|
| MSP430, small model | 16 | 32 | 16 | 64 | unsigned (TI EABI), signed (clang 18) | SLAA534A Tables 2-1, 2-2; `clang-18 --target=msp430 -dM -E` |
| MSP430X, large data model | 16 | 32 | 20 in 32 | 64 | as above | SLAA534A Table 2-2; GCC `-mlarge` |
| AVR | 16 | 32 | 16 | 32 by default, 64 with `-mdouble=64` | signed | [avr-gcc ABI](https://gcc.gnu.org/wiki/avr-gcc); `clang-18 --target=avr -dM -E` |
| m68k with `-mshort` | 16 | 32 | 32 | 64 | signed | GCC M680x0 options |
| H8/300 | 16 unless `-mint32` | | | | | [GCC H8/300 options](https://gcc.gnu.org/onlinedocs/gcc/H8_002f300-Options.html) |
| PDP-11 | 16 unless `-mint32` | | | | | [GCC PDP-11 options](https://gcc.gnu.org/onlinedocs/gcc/PDP-11-Options.html) |

All of the MSP430, AVR and m68k values were confirmed with clang 18 on
this host, except the large data model (clang 18 has no `-mlarge`) and
`-mshort`. MSP430 and AVR are little-endian; MSP430's `wchar_t` is 16
bits, unsigned in the EABI and signed in clang 18.

**What a real architecture would need in CBMC.**
- **MSP430 is the closest match.** It gives a real target for both
  `--16`-like uses: the small model has 16-bit `int` and pointers, and
  the large data model is LP32. Its `double` is 64 bits.
- **AVR's 32-bit `double` cannot be modelled today.** `double_type()`
  always returns IEEE binary64 (`src/util/c_types.cpp`), whatever
  `config.ansi_c.double_width` says.
- **Small pointers leave little room for offsets.** With 16-bit
  pointers, the default of 8 object bits (`default_object_bits` in
  `src/util/config.h`)
  leaves 8 offset bits, so objects larger than 255 bytes need a smaller
  `--object-bits`.
- **Preprocessing would need clang.** No host gcc preprocesses for these
  targets. clang 18 does, with `--target=msp430` (marked experimental)
  or `--target=avr`, but CBMC's preprocessor call passes no `--target`
  today.
- **The signedness of plain `char` must be chosen.** TI's EABI makes
  it unsigned for MSP430, clang 18 signed.

## 10. New architectures

Following section 9, #9745 adds these architectures, so that the uses
of `--16`, `--LP32` and `--ILP64` have real targets:

| `--arch` | data model |
|---|---|
| `cray-t3e` | ILP64, 32-bit `short`, big-endian |
| `avr` | 16-bit `int` and pointers, 32-bit `double` |
| `msp430` | 16-bit `int` and pointers (small memory model) |
| `msp430x` | 16-bit `int`, pointers stored in 32 bits (large data model, LP32) |

Where GCC and clang differ, the flavour decides:

- **Plain `char`:** unsigned for MSP430 in the GCC flavour, as in GCC
  and TI's EABI, and signed in the Clang flavour. For the T3E, signed in
  the GCC flavour, as in GCC's port, and unsigned otherwise, as with
  Cray's compiler.
- **AVR's `long double`:** 64 bits in the GCC flavour, 32 bits in the
  Clang flavour.

Other commits of #9745 that support them:

- `double_type()` follows `double_width`, which AVR needs.
- `--clang` selects the Clang flavour on any operating
  system.
- With `--clang`, the C preprocessor is called with
  `--target=avr` or `--target=msp430`. clang then preprocesses with its
  own freestanding headers. In the GCC flavour, cbmc warns that the
  host's gcc cannot preprocess for these targets.
- goto-cc maps clang's `-target avr` and `-target msp430`
  to the new architectures.

**Remaining limits:**
- clang has no large data model, so with `--arch msp430x --clang` its
  `intptr_t` and `size_t` keep 16 bits, and cbmc warns about that.
- With 16-bit pointers, the default of 8 object bits leaves 8 offset
  bits. Tested with a 300-byte array: with `--arch avr`,
  `p - a == i` fails for a pointer `p = a + i` beyond offset 255, and
  holds with `--object-bits 4`.
- The T3E has no preprocessor that targets it. Its macros come from
  `arch_defines`; the host's other macros remain.
