[CPROVER Manual TOC](../../)

## Floating Point

The CPROVER tools support bit-accurate reasoning about IEEE-754
floating-point and fixed-point arithmetic. The C standard contains a
number of areas of implementation-defined behavior with regard to
floating-point arithmetic:

-   CPROVER supports C99 Appendix F, and thus, the `__STD_IEC_559__`
    macro is defined. This means that the C `float` data type maps to
    IEEE 754 `binary32` and `double` maps to `binary64` and operations
    on them are as specified in IEEE 754.

-   `long double` can be configured to be `binary64`, `binary128`
    (quad precision) or a 96 bit type with 15 exponent bits and 80
    significant bits. The last is an approximation of Intel's x87
    extended precision double data type. As the C standard allows a
    implementations a fairly wide set of options for `long double`, it
    is best avoided for both portable code and bit-precise analysis. The
    default is to match the build architecture as closely as possible.

-   In CPROVER, floating-point expressions are evaluated at the 'natural
    precision' (the greatest of the arguments) and not at a
    higher precision. This corresponds to `FLT_EVAL_METHOD` set to `0`.
    Note that this is a different policy to some platforms (see below).

-   Expression contraction (for example, converting `x * y +   c` to
    `fma(x,y,c)`) is not performed. In effect, the `FP_CONTRACT` pragma
    is always off.

-   Constant expressions are evaluated at \`run' time wherever possible
    and so will respect changes in the rounding mode. In effect, the
    `FENV_ACCESS` pragma is always off. Note that floating point
    constants are treated as doubles (unless they are followed by `f`
    when they are float) as specified in the C standard. `goto-cc`
    supports `-fsingle-precision-constant`, which allows
    the (non-standard) treatment of constants as floats.

-   Casts from int to float and float to float make use of the current
    rounding mode. Note that the standard requires that casts from float
    to int use round-to-zero (that is, truncation).

### x86 and Other Platform-specific Issues

Not all platforms have the same implementation-defined behavior as
CPROVER. This can cause mismatches between the verification environment
and the execution environment. If this occurs, check the compiler manual
for the choices listed above. There are two common cases that can cause
these problems: 32-bit x86 code and the use of unsafe optimisations.

Many compilers that target 32-bit x86 platforms employ a different
evaluation method. The extended precision format of the x87 unit is used
for all computations regardless of their native precision. Most of the
time, this results in more accurate results and avoids edge cases.
However, it can result in some obscure and difficult to debug behaviour.
Checking if the `FLT_EVAL_METHOD` macro is non-zero (for these platforms
it will typically be 2), should warn of these problems. Changing the
compiler flags to use the SSE registers will resolve many of them, give
a more standards-compliant platform and will likely perform better. Thus
it is *highly* recommended. Use `-msse2 -mfpmath=sse` to enable this
option for GCC. Visual C++ does not have an option to force the
exclusive use of SSE instructions, but `/arch:SSE2` will pick SSE
instructions "when it \[the compiler\] determines that it is faster to
use the SSE/SSE2 instructions" and is thus better than `/arch:IA32`,
which exclusively uses the x87 unit.

The other common cause of discrepancy between CPROVER results and the
actual platform are the use of unsafe optimizations. Some higher
optimisation levels enable transformations that are unsound with respect
to the IEEE-754 standard. Consult the compiler manual and disable any
optimizations that are described as unsafe (for example, the GCC options
`-ffast-math`). The options `-ffp-contract=off` (which replaces
`-mno-fused-madd`), `-frounding-math` and `-fsignaling-nans` are needed
for GCC to be strictly compliant with IEEE-754.

### Rounding Mode

CPROVER supports the four rounding modes given by IEEE-754 1985; round
to nearest (ties to even), round up, round down, and round towards zero.
By default, round to nearest is used. However, command line options
(`--round-to-zero`, and so on) can be used to override this. If more control
is needed, CPROVER has models of `fesetround` (for POSIX systems) and
`_controlfp` (for Windows), which can be used to change the rounding
mode during program execution. Furthermore, the inline assembly commands
fstcw/fnstcw/fldcw (on x86) can be used.

The rounding mode is stored in the (thread local) variable
`__CPROVER_rounding_mode`, but users are strongly advised not to use
this directly.

### Sign and Payload of NaN Results

IEEE 754 does not specify the sign of a NaN that an arithmetic operation
or a conversion returns, and only recommends that the result propagates
the payload (the fraction bits) of a NaN operand; only negation, `fabs`
and `copysign` set the sign bit of a NaN, as of any other value, and
keep its payload. Platforms differ: on x86, a NaN result is a NaN
operand, quieted if it is signalling, and invalid operations such as
`0.0 / 0.0`, `inf - inf` or `sqrt(-1.0)` return a negative NaN. On Arm,
a NaN result propagates a NaN operand as well, but invalid operations
return a positive NaN. On RISC-V, every NaN result is the positive
canonical NaN. By default, CPROVER follows the architecture selected
with `--arch` (the one CPROVER runs on, unless specified otherwise).

When several operands are NaNs, the architecture's rule chooses the
one that the result propagates. CPROVER models these rules after the
vendor manuals and the per-target settings of QEMU (see the
`set_arch_spec_*` functions in `src/util/config.cpp` for the sources);
`fma(a, b, c)` computes `a * b + c`:

| Architecture | Two NaN operands | `fma(a, b, c)` | `fma(0, inf, c)` | Default NaN |
|---|---|---|---|---|
| x86 (SSE) | first | a, b, c | c | `0xFFC00000` |
| Arm | signalling first, then first | signalling first, then c, a, b | default NaN if c is quiet | `0x7FC00000` |
| POWER | first | a, c, b | c | `0x7FC00000` |
| s390x | signalling first, then first | signalling first, then a, b, c | default NaN | `0x7FC00000` |
| SPARC | signalling first, then second | signalling first, then c, b, a | c | `0x7FFFFFFF` |
| LoongArch | signalling first, then first | signalling first, then c, a, b | c | `0x7FC00000` |
| HPPA | signalling first, then first | a, b, c | c | `0x7FA00000` |
| Alpha | second | c, b, a | c | `0x7FC00000` |
| RISC-V | default NaN | default NaN | default NaN | `0x7FC00000` |
| MIPS, SH-4 | default NaN | default NaN | default NaN | `0x7FBFFFFF` |
| WebAssembly (`--arch emscripten`) | nondeterministic | nondeterministic | nondeterministic | nondeterministic |
| others, and `--arch none` | first | a, b, c | c | `0x7FC00000` |

The default NaN is given in single precision; in other formats, its
sign and most significant fraction bits are the same, and the least
significant fraction bit shown is replicated into the remaining ones
(as QEMU's `default_nan_pattern` specifies), so that, e.g., the default
NaN of SPARC in double precision is `0x7FFFFFFFFFFFFFFF`.

A NaN is signalling if the most significant bit of its fraction is
clear, as IEEE 754-2008 recommends, except on HPPA, SH-4 and MIPS with
its legacy NaN encoding, where it is signalling if this bit is set. For
MIPS, CPROVER models the legacy NaN encoding of the MIPS ABIs it
supports, and not the IEEE 754-2008 encoding of MIPS R6 (`-mnan=2008`).
As QEMU does, CPROVER returns the default NaN for every NaN result
there, although the MIPS architecture manual says that a quiet NaN
operand is propagated "when possible", as the FPU emulator of Linux
does; properties of the payload of NaN results that CPROVER proves for
MIPS may therefore not hold on all MIPS systems. The x87 FPU, which GCC
uses for `long double` on x86, and for all floating-point types on i386
unless `-mfpmath=sse` is given, returns the NaN operand with the larger
significand; CPROVER applies the SSE rule instead.

A NaN result that propagates a NaN operand keeps its sign and payload,
and quiets it if it is signalling by setting the most significant
fraction bit (on HPPA, by clearing it and setting the second one, as
QEMU does; the PA-RISC architecture leaves it to the implementation
whether to set the second bit if other fraction bits are set). A
conversion keeps the most significant bits of the payload: converting
to a wider format appends zeros to the fraction, and converting to a
narrower one drops its least significant bits (on HPPA, the second
fraction bit is then set if no bit remains set).

The rules above apply to evaluations at execution time. C evaluates
constant expressions (such as enumeration values, case labels and the
conditions of `_Static_assert`), and the initializers of objects with
static or thread storage duration (ISO 9899:2011 F.8.5), during
translation. The compiler computes these with its own arithmetic,
independently of the hardware, and CPROVER does so with the rule of the
compiler of its configuration (GCC on Linux, Clang on macOS and
FreeBSD, Visual Studio on Windows, or as `--os`, and for goto-cc, its
`--native-compiler` option, select):

| Compiler | NaN operands | `inf - inf` | `0 * inf`, `0 / 0`, `inf / inf` |
|---|---|---|---|
| GCC | first | positive | the sign of the product |
| Clang | first | positive | positive |
| Visual Studio | first | negative | negative |
| others | first | positive | positive |

For example, `static double d = 0.0 / 0.0;` is a positive NaN also on
x86, and `static double e = 0.0 / -0.0;` is negative with GCC and
positive with Clang. A NaN operand is propagated with its payload, as
above, and conversions keep the sign of a NaN. Invalid operations give
the quiet NaN of the compiler with the sign of the table, `0x7FC00000`
in single precision (with GCC, the NaN that `nan("")` returns), rather
than the default NaN of the architecture, which differs on x86, SPARC,
HPPA, MIPS and SH-4 (for example, GCC gives
`static float f = 0.0f / 0.0f;` the bits `0x7FC00000` on SPARC). On
HPPA, SH-4 and MIPS, GCC uses the NaN encoding of the architecture
(`mips_single_format` and the like in `gcc/real.cc`): its quiet NaN is
`0x7FBFFFFF`, a conversion of this NaN to a wider format sets all new
fraction bits, and quieting a signalling NaN clears the most
significant fraction bit and sets the second one only if no other
fraction bit is set. Clang computes with the IEEE 754-2008 encoding on
all architectures (LLVM's `APFloat`), also on MIPS. GCC folds invalid
operations in initializers only, and rejects other constant expressions
with them, which CPROVER accepts. Visual Studio rejects constant
divisions by zero; that its invalid operations give a negative NaN is
noted in the `NAN` macro of the UCRT's `corecrt_math.h`. The rule of
Visual Studio for NaN operands, and the rules of the other compilers
(armcc and CodeWarrior), for which CPROVER follows the recommendation
of IEEE 754-2019, are not verified. Neither `--nan-with-nondet-sign`
nor the nondeterminism of WebAssembly applies to these evaluations, as
the compiler gives them a deterministic result. An array size that
depends on floating-point arithmetic is not an integer constant
expression, so that the array has variable length, and C evaluates its
size at execution time; CPROVER applies the rule of the architecture to
it.

As GCC and Clang do, CPROVER evaluates `__builtin_nan`,
`__builtin_nanf`, `__builtin_nanl`, `__builtin_nans`, `__builtin_nansf`
and `__builtin_nansl` of a string literal during translation, so that
they are constant expressions (glibc's `NAN` macro is
`__builtin_nanf("")`), if the compiler parses the string as the payload:
GCC accepts the empty string or a decimal, octal (`0`) or hexadecimal
(`0x`) number, after optional white space and sign, and Clang the empty
string or a decimal, octal (`0` or `0o`), hexadecimal (`0x`) or binary
(`0b`) number. The result is a positive NaN whose fraction field holds
the least significant bits of the payload, with the most significant
fraction bit set (`__builtin_nan`) or clear (`__builtin_nans`, which
then sets the next bit if no other one is set), as IEEE 754-2008
recommends. On HPPA, SH-4 and MIPS, GCC clears the most significant
fraction bit of a quiet NaN and sets it in a signalling one
(`__builtin_nanf("0x5")` is `0x7F800005`), and the empty string selects
its quiet NaN `0x7FBFFFFF` or the signalling NaN `0x7FFFFFFF`; Clang
gives `__builtin_nan` on MIPS the bits of `__builtin_nans` elsewhere,
and the other way round (`__builtin_nanf("")` is `0x7FA00000`). Other
calls are evaluated at execution time by the library models, see below,
which parse the string as GCC does during translation; for some strings
that Clang does not parse, such as `"-1"`, the `nan` of glibc, which
Clang calls, gives a NaN without payload instead.

The architecture does not fully determine NaN results at execution time
either: compilers may swap the operands of commutative operations (such
as the multiplicands of `fma`), which changes the NaN that the rules
above choose, evaluate operations on constants during compilation also
in code that runs at execution time (without optimisation, GCC does so
for operations with NaN operands, and Clang also for invalid operations
on constants), or move negations across other operations (Clang
compiles `-x * y` for AArch64 to an instruction that negates the
product). The option `--nan-with-nondet-sign` makes the sign of every
NaN result of an arithmetic operation or conversion at execution time
nondeterministic, which covers all of these cases as far as the sign is
concerned. For WebAssembly, whose specification makes this sign
nondeterministic, this is the default. WebAssembly makes the payload
nondeterministic as well: a NaN result is the canonical NaN (only the
most significant fraction bit set) if all NaN operands are canonical,
and otherwise any NaN whose most significant fraction bit is set;
CPROVER models this for `--arch emscripten`. CPROVER chooses the
nondeterministic sign and payload once per expression rather than once
per evaluation: two evaluations of the same operation on the same
operand values (for example, of `x + y` twice, with no assignment to
`x` or `y` in between) yield the same NaN, although WebAssembly allows
them to differ. The same applies to the sign with
`--nan-with-nondet-sign`. With `--nan-with-nondet-sign`, the payload
still follows the rules above, as IEEE 754 recommends propagating it;
when a compiler swaps the operands of an operation with two NaN
operands, the payload of the result changes as well, which the option
does not cover.

The SMT-LIB floating-point theory, which CPROVER uses with `--fpa` and
by default with some SMT solvers (such as cvc5 and Bitwuzla), has a
single NaN without a sign or payload. With this theory, only the NaN
results that CPROVER computes from constants before calling the solver
follow the rules above; the solver treats the sign of all other NaNs as
positive (#9209), and `--nan-with-nondet-sign` (or WebAssembly) has no
effect on them, which CPROVER warns about. The payloads of these NaNs
are not modelled either: their bit patterns, as read through a union or
`memcpy`, may be those of any NaN (#9208).

### Math Library

CPROVER implements some of `math.h`, including `fabs`, `fpclassify`, and
`signbit`. It has very limited support for elementary functions. Care
must be taken when verifying properties that are dependent on these
functions as the accuracy of implementations can vary considerably. The
C compilers can (and many do) say that the accuracy of these functions
is unknown.

For NaN arguments, the models return the NaNs that glibc and GCC return
on the selected architecture, which follow from the rules above (for
example, `sqrt(x)` returns `x + x` for a NaN `x`). `fmax` and `fmin`
ignore a quiet NaN argument, and return `x + y` if an argument is a
signalling NaN (for two quiet NaN arguments, glibc for RISC-V returns
the canonical NaN). `pow(x, +-0)` and `pow(1, y)` are 1 also for a quiet
NaN, and `x + y` for a signalling one; for two NaN arguments, `pow`
returns `x + y`, which GCC compiles as `y + x` for AArch64. glibc's
`issignaling` (`__issignaling`, `__issignalingf` and `__issignalingl`)
uses the encoding of signalling NaNs described above, except on SH-4,
where glibc uses the IEEE 754-2008 encoding, unlike GCC and the
hardware. `nan`, `__builtin_nan` and `__builtin_nans` (glibc's `NAN`
and `SNAN` macros), and their `float` and `long double` variants,
return the NaN that GCC computes for a string literal: the string is a
decimal, octal (with a leading `0`) or hexadecimal (with a leading `0x`)
number, after optional white space and a sign, which is ignored; its
least significant bits are the payload. For any other string, they
return the NaN that the empty string selects. Other C libraries differ:
for example, musl (which Emscripten uses) and the libm of FreeBSD return
`y` for two NaN arguments of `fmax`, and the other argument for one
signalling NaN.

### Fixed-point Arithmetic

CPROVER also has support for fixed-point types. The `--fixedbv` flag
switches `float`, `double`, and `long double` to fixed-point types. The
length of these types is platform specific. The upper half of each type
is the integer component and the lower half is the fractional part.


