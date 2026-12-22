[CPROVER Manual TOC](../../)

## Modeling Inline Assembly

CBMC supports GCC-style (`asm`/`__asm__`) and MSVC-style (`__asm {}`)
inline assembly syntax. Blocks in braces (`asm { ... }`, `__asm { ... }`,
and `__asm__ { ... }`, which Clang and Apple's GCC accept with
`-fasm-blocks`) and functions whose body is a block of assembly (as in
`void asm f(int *p) { ... }`, which Apple's GCC and CodeWarrior accept) use
Intel syntax and name C variables; CBMC treats them as MSVC-style blocks in
all modes. Before verification, the `remove_asm` pass replaces each
inline-assembly statement by goto-program instructions:

- On x86 (`--arch i386`, `--arch x86_64`, or `--arch x32`, which uses the
  x86-64 instructions with 32-bit pointers), AArch64 (`--arch arm64`), and
  AArch32 (`--arch arm`, `armel`, or `armhf`), the default being the host
  architecture, a GCC-style statement is **interpreted** if CBMC's
  instruction semantics for the architecture support all of its
  instructions (see "x86 Instruction Semantics", "AArch64 Instruction
  Semantics", and "AArch32 Instruction Semantics" below): it is translated
  into goto-program instructions with the same effect on the C program
  state.
- Otherwise, if CBMC models every instruction of the statement (see
  "Supported Instructions" below, on any architecture), the statement is
  translated into the corresponding fences or calls to library functions,
  followed by assignments to its output operands.
- Otherwise the statement is **approximated conservatively**: everything the
  statement may change, as far as CBMC can tell from its operands, is
  assigned a nondeterministic value, and a warning that says why the
  statement is not modeled is printed. The modeled instructions of such a
  statement are not translated either.

A statement with an empty assembly template has no instructions, so CBMC
models it. Such a statement only writes its output operands (see Output
Operands below); without outputs, as in the compiler barrier
`asm volatile("" ::: "memory")`, it does nothing.

None of the instructions in the tables below jumps, so an `asm goto`
statement whose instructions are all listed there continues with the next
statement. An interpreted `asm goto` statement jumps to the label that its
instructions jump to.

### x86 Instruction Semantics

The x86 semantics cover the instructions that kernel and library code
commonly uses in inline assembly, with AT&T syntax:

- data movement: `mov`, `movabs`, `movzx`/`movz*`, `movsx`/`movs*`, `lea`,
  `xchg`, `bswap`, `cmov<cc>`, `set<cc>`, sign extensions of the accumulator
  (`cltq`, `cwtl`, `cltd`, `cqto`, ...);
- arithmetic and logic, with the flags they set: `add`, `adc`, `sub`, `sbb`,
  `and`, `or`, `xor`, `not`, `neg`, `inc`, `dec`, `cmp`, `test`, and the
  carry flag instructions `clc`, `stc`, and `cmc`;
- shifts and rotates (`shl`, `sal`, `shr`, `sar`, `rol`, `ror`), bit tests
  (`bt`, `bts`, `btr`, `btc`), and bit scans and counts (`bsf`, `bsr`,
  `tzcnt`, `lzcnt`, `popcnt`);
- atomics: the `lock` prefix, `xchg` with a memory operand, `xadd`,
  `cmpxchg`;
- control flow within the statement: `jmp`, `j<cc>` to local and C labels
  (`asm goto`), and flag outputs (`=@cc<cc>`);
- fences (`mfence`, `lfence`, `sfence`), the x87 control word (`fstcw`,
  `fnstcw`, `fldcw`), and instructions without effect on the C program state
  (`nop`, `pause`, `cli`, `sti`, `hlt`, `wrmsr`, `out`); `cpuid`, `rdtsc`,
  `rdtscp`, `rdmsr`, and `in` produce nondeterministic values.

Operands follow GCC's rules: inputs are evaluated before the first
instruction (and are subject to the checks CBMC performs), register outputs
are assigned after the last instruction, and memory operands are accessed in
place. Values that the architecture leaves undefined (such as some flags, or
the destination of `bsf` with a zero source) are nondeterministic, and so are
the bits of a register above the width of the input operand it holds, when
an instruction may read them. For an operand whose constraint allows both a
register and memory (such as `"rm"` or `"g"`), the compiler may choose
either, and the effect of an instruction may depend on the choice (a 32-bit
write clears the upper half of a 64-bit register, but not of memory): both
choices are modeled, and one of them is chosen nondeterministically. The

checks for undefined behaviour of C (such as `--signed-overflow-check`) do
not apply to the instructions, which have defined results on the hardware;
the checks of memory accesses do.

A statement is not interpreted (and hence approximated, unless all of its
instructions are listed in the tables below) if it:

- contains an instruction, operand, prefix, or directive that the semantics
  do not support, or instructions in another section (such as exception
  fixups, which run when an instruction faults);
- is in Intel syntax: the x86 semantics read AT&T syntax only. `goto-cc`
  records the dialect that `-masm=intel` selects on each statement, so that
  this also applies when another tool processes the goto binary; a template
  that switches to Intel syntax with `.intel_syntax` is not interpreted
  either;
- contains an instruction without a size suffix whose operand size is not
  given by a register operand (other than the count of a shift): the
  assembler does not see the C type of a memory operand, and uses a default
  size instead;
- has more than three operands that may be in a register or in memory, or a
  constraint with several alternatives (such as `"r,m"`), or reads an
  operand that may also be an immediate (such as `"ri"` or `"g"`) in a way
  that depends on whether it is one (at a width other than its own, or as the
  bit offset of `bt` into memory);
- contains data in another section that refers to one of its labels or, for
  `asm goto`, to one of its C labels, other than in `.smp_locks` (the lock
  prefixes that the Linux kernel removes on a single processor) and the
  sections that the linker discards (`.discard.*`): such data records the
  label for run-time patching, as do the Linux kernel's jump tables (static
  branches), or as the place where execution continues when an instruction
  faults, as do exception tables. The approximation of such an `asm goto`
  statement jumps to any of its labels. Other data in other sections is
  ignored;
- relies on more than GCC's operand contract guarantees: it writes an
  input-only operand that is held in a register (GCC assumes the register
  unchanged, and may hold two inputs with the same value in one register),
  or it reads an input operand held in a register, or the address of a
  memory operand, after it wrote an output operand without the earlyclobber
  modifier `&` (GCC may allocate both to the same register; for an output
  that holds its own value when the statement starts, as with `+`, only
  operands of the same width are considered);
- stores to memory relative to the `%fs` or `%gs` segment, whose base CBMC
  does not model (with a zero base, as for `%gs` in x86-64 Linux user space,
  the store changes the object at the address), at a memory operand, or in
  a statement with a `"memory"` clobber or a memory output. Other
  segment-relative stores change no C object, as GCC's operand contract
  requires, and segment-relative loads produce nondeterministic values;
- has more than one output operand, or a `"memory"` clobber, and a register
  output whose address depends on the program state (as `arr[idx]` does):
  compilers differ in whether they compute that address before the
  statement or after writing the other outputs;
- writes a register that is neither bound to an operand nor clobbered: as
  CBMC does not track register variables (`register long x asm("rax")`),
  such a write may change a C variable;
- accesses memory at an address that may be computed from a value that CBMC
  does not model, such as a register that the statement does not initialise
  (which may hold a register variable) or a value that is nondeterministic
  (such as one produced by `rdtsc`): CBMC could not tell which object the
  access changes.

A lock-prefixed instruction (or `xchg` with a memory operand) is an atomic
section with a full fence; the other instructions of the statement are not
part of that atomic section.

### AArch64 Instruction Semantics

The AArch64 semantics cover:

- data movement and processing on general-purpose registers, with the
  condition flags: `mov`, `mvn`, `movz`, `movk`, `movn`, `neg`, `negs`,
  `add`, `adds`, `sub`, `subs`, `and`, `ands`, `orr`, `eor`, `bic`, `bics`,
  `orn`, `eon`, `lsl`, `lsr`, `asr`, `ror`, `cmp`, `cmn`, `tst`, and the
  conditional selects (`csel`, `csinc`, `csinv`, `csneg`, `cset`, `csetm`);
- loads and stores of single registers (including acquire/release
  variants) and of register pairs (`ldp`, `ldnp`, `ldpsw`, `stp`, `stnp`),
  without writeback, the LSE atomics (`ldadd`, `ldclr`, `ldeor`, `ldset`,
  `ldsmax`, `ldsmin`, `ldumax`, `ldumin`, their `st` forms, `swp`, `cas`),
  and load-exclusive/store-exclusive (`ldxr`, `ldaxr`, `stxr`, `stlxr`,
  `clrex`); the two accesses of a pair are not one atomic access;
- branches within the statement and to the labels of `asm goto`, and flag
  outputs (`=@cc<cc>`);
- barriers: `dmb` and `dsb` order the accesses that their option selects
  (no option or one of `sy`, `ish`, `osh`, `nsh` orders all accesses, an
  option ending in `ld` orders loads before later loads and stores, and an
  option ending in `st` orders stores before later stores and, for `dsb`,
  before later loads), and `isb` orders nothing by itself;
- `mrs` and `msr` of the flags (`nzcv`), and `msr` of the interrupt masks
  (`daif`, `daifset`, `daifclr`); `mrs` of other system registers produces
  a nondeterministic value, and `msr` of other system registers (such as
  `fpcr`, which sets the rounding mode) is not modeled;
- instructions without effect on the C program state: `nop`, `yield`,
  `wfe`, `wfi`, `sev`, `sevl`, `csdb`, `esb`, `sb`, `prfm`, and `hint #<n>`
  with the number of one of these hints or of `dgh`, `psb csync`,
  `tsb csync`, `gcsb dsync`, `clrbhb`, or a `bti` variant. Other numbers of
  `hint`, such as those of the pointer authentication instructions (which
  write x16, x17, or x30) and of `chkfeat` (which writes x16), are not
  interpreted.

A load-exclusive followed by a store-exclusive in the same statement, with
no other memory access, branch, or label in between, is an atomic section.
Otherwise the load-exclusive is a plain load, and a later store-exclusive is
not atomic with it (for example, in a compare-and-swap loop that branches
past the store-exclusive if the values differ): the architecture does not
guarantee the reservation across another memory access, and a branch to a
label between the two may bypass the load-exclusive.
The store-exclusive succeeds or fails nondeterministically, as the
architecture permits spurious failures, and so does a store-exclusive
without a preceding load-exclusive in the statement (a load-exclusive may
have executed before).

A statement usually retries the sequence until the store succeeds, as in
`1: ldxr x0, [x2]; add x0, x0, #1; stxr w1, x0, [x2]; cbnz w1, 1b`. If a
failed attempt has no effect (the loop writes memory only with the
store-exclusive, does not read a register or flag before writing it, and
writes the same registers and flags in every attempt), the executions that
retry reach the same states as the one whose last attempt succeeds. CBMC then
replaces the branch that retries by the assumption that it is not taken
(which implies that the store succeeded), so that the statement contains no
loop. This requires the branch to be taken only when the store fails: CBMC
substitutes the code between the store-exclusive and the branch into the
branch condition, and checks that the condition simplifies to false when the
store succeeds (and the status is 0). This holds, for example, for `cbnz` of
the status, `tbnz` of its bit 0, `bne` (`b.ne`) after `teq` or `cmp` of the
status with 0 or after `tst` of it with 1, and `beq` (`b.eq`) or `bhs`
(`b.hs`) after `cmp` of the status with 1. The loop must also contain no
other label or branch and no call. Other retry loops remain loops: symbolic
execution needs an unwinding bound for them, and their unwinding assertions
fail. A replaced loop still counts as a loop for GCC's operand contract (see
above), as the hardware may retry: if an attempt writes an output operand
without `&` before a later attempt reads an input operand, the statement is
approximated.

As the replaced loops are no longer loops, the loops of a function that
contains them are numbered differently than in versions of CBMC that kept
them as loops (see `--show-loops`): an `--unwindset` option written for such
a version, which names loops by their numbers (as in `main.2:5`), may now
refer to a different loop, or to none.

A store-exclusive fails if the exclusive monitor is cleared, by `clrex` or
by an earlier store-exclusive. CBMC decides the monitor state along the
control flow: it takes the monitor to be cleared after `clrex` or a
store-exclusive only until the next label, as a branch to the label may skip
the clearing instruction; after a label, a store-exclusive succeeds or fails
nondeterministically.

### AArch32 Instruction Semantics

The AArch32 semantics cover A32 and T32 (Thumb) code in unified or divided
syntax:

- data processing on general-purpose registers, with the condition flags
  (`s` suffix) and conditional execution (condition suffixes, and `it`
  blocks): `mov`, `mvn`, `movw`, `movt`, `add`, `adc`, `sub`, `sbc`, `rsb`,
  `neg`, `and`, `orr`, `eor`, `bic`, `lsl`, `lsr`, `asr`, `ror`, `mul`,
  `cmp`, `cmn`, `tst`, `teq`, `clz`, `rev`, `rev16`, `rbit`, `uxtb`, `uxth`,
  `sxtb`, `sxth`, with register or immediate operands (not shifted
  registers); the shifts with an `s` suffix set C to the last bit shifted
  out, while C is nondeterministic after `muls`, and after `movs`, `mvns`,
  and the logical operations with an immediate operand (for which C depends
  on the encoding of the immediate);
- loads and stores of single registers (`ldr`, `ldrb`, `ldrh`, `ldrsb`,
  `ldrsh`, `str`, `strb`, `strh`) with an immediate or register offset (not
  with writeback), and load-exclusive/store-exclusive (`ldrex`, `strex`,
  their byte and halfword forms, and `clrex`), as on AArch64 (see above);
  a conditional store-exclusive, as in compare-and-swap sequences, is
  modeled if it is the only store-exclusive of the statement, but a
  statement with a conditional load-exclusive, or with a conditional
  store-exclusive and another store-exclusive, is not interpreted;
- loads and stores of multiple registers (`ldm`, `stm`, with the address
  modes `ia`, `ib`, `da`, `db` and their stack aliases, with or without
  writeback) of registers named in the list, or of a single operand
  reference, and `push` and `pop` (also as `stmdb sp!` and `ldmia sp!`);
- branches within the statement and to the labels of `asm goto` (`b`,
  `b<cc>`, `cbz`, `cbnz`), and flag outputs (`=@cc<cc>`);
- barriers (`dmb`, `dsb`, `isb`, and their CP15 forms), `mrs` and `msr` of
  the flags (`apsr`, `cpsr`), the interrupt masks (`msr` of `cpsr_c`,
  `cpsid`, `cpsie`), hints (`nop`, `yield`, `wfe`, `pld`, ...), and CP15
  cache and TLB maintenance and thread ID registers (`mcr`); `mrs` of other
  special registers and `mrc` produce nondeterministic values. Of the cache
  maintenance operations, those that invalidate data or unified caches
  without cleaning them (`mcr p15, 0, Rt, c7, c6, 1`, for example) are not
  modeled, as they may discard data that is not written back to memory.

In divided syntax, which GCC uses for inline assembly in A32 code and for
Thumb-1 targets, Thumb-1 instructions such as `add` set the flags without an
`s` suffix. Unless the statement starts with `.syntax unified`, or uses an
instruction or form that the assembler does not accept in divided syntax for
Thumb-1 targets (such as conditional execution, `it`, `.w`, or `clz`;
ARMv8-M Baseline has `movw`, `movt`, `cbz`, `cbnz`, and `ldrex`), the flags
are nondeterministic after a data-processing instruction without `s` suffix,
and after `movs`, which is then `adds` with `#0`. They are so in any case if
the statement selects divided syntax with `.syntax divided`, which applies to
Thumb-2 code as well.

A statement that changes the interrupt masks or the processor mode with `msr`
is not interpreted if it names any of the registers r8 to r14, which are
banked by mode, if it uses `push` or `pop`, which address the stack through
the banked `sp`, or if it uses an operand, which the compiler may allocate to
one of these registers, after the first such `msr` (the source of that `msr`
may be an operand). The processor mode itself is not modeled: a statement that
leaves the processor in another mode, such as `msr cpsr_c, #0x1f`, is
interpreted as if the mode were unchanged, although the code after it uses the
banked registers of the new mode (`sp` and `lr`, and r8 to r12 in FIQ mode),
including the registers from which the compiler reads output operands. Reading
or writing `pc` is not modeled.

The registers that `push` saves are kept on a stack of the statement's own:
the memory below the stack pointer belongs to no C object. This requires the
pushes and pops of a statement to be balanced, unconditional, and without a
label or branch between a push and its pop, and the statement not to use `sp`
or a memory operand (which the compiler may address relative to `sp`) while
registers are pushed; other statements with `push` or `pop` are not
interpreted. A register that is saved and restored must still be clobbered
if the statement writes it in between, as the compiler may place an operand
in it. Without `.syntax unified` or another sign that the statement is not
Thumb-1 code, `ldm` and `stm` without writeback are not interpreted: in
divided syntax for Thumb-1, `ldmia r0, {r1}` is assembled with writeback.

### Supported Instructions

CBMC splits the assembler text into instructions at newlines and `;`, except
in MSVC-style blocks, where `;` starts a comment that extends to the end of
the line, as in MASM. On x86 (and in MSVC-style blocks), Power, MIPS, RISC-V,
s390, and LoongArch, `#` starts a comment that extends to the end of the line.
For the other targets (see `--arch`), including ARM and AArch64, `#` starts a
comment only at the start of a line or statement; elsewhere it introduces an
immediate operand, as in `dmb #11`.

#### x86

| Instruction | Effect in CBMC |
|---|---|
| `mfence` | Full memory fence |
| `lfence` | Orders loads before later loads and stores; a store may still be delayed beyond a later load |
| `sfence` | Orders stores before later stores; a store may still be delayed beyond a later load |
| `fstcw` / `fnstcw` | Stores the rounding mode (`__CPROVER_rounding_mode`) to bits 10 and 11 of the operand; the other bits of the control word (exception masks and precision control) are nondeterministic |
| `fldcw` | Sets the rounding mode from bits 10 and 11 of the operand |
| `stmxcsr` | Stores the rounding mode to bits 13 and 14 of the operand; the other bits of the SSE control and status register are nondeterministic |
| `ldmxcsr` | Sets the rounding mode from bits 13 and 14 of the operand |
| `nop`, `pause` | No effect |

For GCC-style statements, the operand of `fstcw`, `fnstcw`, `fldcw`,
`stmxcsr`, and `ldmxcsr` must be an operand reference (`%0`, `%1`, ...); for
MSVC-style blocks, it must be the name of a variable, and the only variable
of that name among the local variables and parameters of the enclosing
function and the global variables (as CBMC does not know which of them is
in scope). Neither the `lock` prefix nor the read-modify-write instructions
that take it are modeled, and neither is `xchg`, so statements using them
are approximated.

#### ARM

| Instruction | Effect in CBMC |
|---|---|
| `dmb`, `dsb` | Full fence without an option or with option `sy`, `ish`, `osh`, or `nsh`; with an option ending in `ld` (such as `ishld`), loads are ordered before later loads and stores; with an option ending in `st` (such as `ishst`), stores are ordered before later stores, and a `dsb` also orders them before later loads, as it waits for the stores to complete before any later instruction executes |
| `isb` | Empty fence; no observable effect unless combined with a branch |
| `nop`, `yield` | No effect |

The barrier options can also be given as immediates: `#15` is `sy`, `#14`
`st`, `#13` `ld`, `#11` `ish`, `#10` `ishst`, `#9` `ishld`, `#7` `nsh`, `#6`
`nshst`, `#5` `nshld`, `#3` `osh`, `#2` `oshst`, and `#1` `oshld`. The other
values are reserved, and barriers with them are not modeled.

#### Power

| Instruction | Effect in CBMC |
|---|---|
| `sync`, `hwsync` | Full memory barrier |
| `lwsync` | Lightweight sync: orders loads before later loads and stores, and stores before later stores, but not stores before later loads |
| `eieio` | Orders stores before later stores |
| `isync` | Empty fence; no observable effect unless combined with a branch |
| `nop` | No effect |

Only the x86 fences, `fstcw`, `fnstcw`, `fldcw`, `stmxcsr`, `ldmxcsr`,
`nop`, and `pause` are modeled in MSVC-style blocks.

### Output Operands

If CBMC models every instruction of a GCC-style statement, the output
operands with an `=` constraint are written as follows, after the
instructions:

- An output that a modeled instruction writes (the operand of `fstcw`,
  `fnstcw`, or `stmxcsr`) receives the value that the instruction stores.
- An output that is tied to an input operand by a matching constraint (an
  input constraint that is the number of the output, as in
  `asm("" : "=r"(x) : "0"(y))`, or its symbolic name in brackets, as in
  `"[out]"`) receives the value of that input, as none of the modeled
  instructions changes the register that holds both. This requires that the
  types of input and output are the same, or are integer, enumeration, or
  pointer types of the same width; otherwise the output is treated as not
  tied.
- Any other output is assigned a nondeterministic value: none of the
  modeled instructions writes it, so it receives whatever the register (or
  memory location) that the compiler chose for it holds.

All inputs and the addresses of all outputs are evaluated before any output
is written. A statement with more than one output, one of which has an
address that depends on the program state (as `arr[idx]` does), is
approximated instead: compilers differ in whether they compute that address
before or after writing the other outputs (GCC at `-O0` computes it after).
In-out operands (those with a `+` constraint) keep their values
unless a modeled instruction writes them.

### Conservative Approximation

The operands of a GCC-style statement are evaluated before the statement,
including any side effects they have. If the statement contains an
instruction that is not modeled, then

1. the input operands (and the in-out operands, those with a `+`
   constraint) are read, which makes them subject to the checks that CBMC
   performs, for example `--pointer-check`;
2. the objects that the input and in-out operands point to, and all objects
   reachable from these, are assigned nondeterministic values. This includes
   operands of pointer type, arrays (which decay to pointers), pointers cast
   to integer types (as in `(uintptr_t)&x`), and the pointer members of
   operands of struct or union type;
3. if the statement has a `"memory"` clobber, or no operands and no clobbers
   at all (basic assembly), all objects of static lifetime, all local
   variables whose address is taken of all functions on the call stack, and
   all objects reachable from these are assigned nondeterministic values;
4. the output operands are assigned nondeterministic values, at the
   addresses they had before the statement and, for outputs whose address
   depends on the program state, also at the addresses they have after it,
   and an `asm goto` statement jumps to any of its labels, or continues with
   the next statement;
5. the rounding mode is assigned a nondeterministic value.

Symbolic execution computes the reachable objects from the value sets of the
pointers stored in the objects (following pointers transitively), so this
includes, for example, all nodes of a linked list whose head is stored in a
variable of static lifetime. The pointers stored in the objects that are
changed are not made arbitrary: each of them is assigned a nondeterministic
choice among its previous value, null, the following candidates, and a
pointer to any aligned position (see below) within the objects that the
candidates point to, at which an object of the pointer's target type fits: the
pointers previously stored in the changed objects, and the reachable objects
(of a compatible type). The statement can thus relink a list or advance a
pointer within an array, and dereferencing the pointers afterwards remains
precise.

Two kinds of memory have no address that CBMC knows, and are changed as
well. Dereferencing a pointer variable whose target is not known (for
example, the result of a function without a body) yields a placeholder
object for that variable; the placeholder objects of the reachable pointer
variables are changed (the pointers stored in them are not candidate values
of other pointers, as they are mostly not written). Memory at integer
addresses (such as a memory-mapped register accessed as
`*(volatile int *)0x1000`), which CBMC models as the array
`__CPROVER_memory`, is changed if the statement may access arbitrary memory
(item 3 above), or if a reachable pointer may point to an integer address.

MSVC-style blocks have no operand interface. If a block contains an
instruction that is not modeled, each local variable (or parameter) of the
enclosing function that the block names (all of them, if a name is
shadowed) is treated like an output operand and like an input operand of
pointer type, and the block is treated as having a `"memory"` clobber. A
member access such as `s.a` names the variable `s`.

### Limitations

- The approximation only reaches the objects listed above. Objects that the
  statement can reach only through pointers that CBMC does not track (for
  example, pointers stored in local variables of a caller whose address is
  not taken) keep their values. If an operand whose target is not known is
  not a pointer variable (or computed from one by pointer arithmetic and
  casts), for example a pointer read from uninitialized memory, a warning is
  printed, as the object it points to is not changed. As for C code, CBMC
  does not consider that two pointers whose targets are not known may point
  to the same object: changing the placeholder object of one of them does not
  change that of the other.
- A pointer stored in a changed object is restricted to the candidate values
  described above. The approximation thus assumes that the statement does
  not store other pointers in it: no pointer one past the end of an object or
  to a position at which an object of the pointer's target type does not fit
  entirely, no pointer to an object that is not reachable, no pointer into an
  object of a different type unless a pointer of a compatible type previously
  pointed into it, and no pointer computed from an integer. Dereferencing a
  pointer that may point to other positions than the start of an object, such
  as `p[1]` for a pointer `p` into an array, may fail the pointer checks after
  the statement, as the statement may have moved `p` to the last element.
- A pointer that the statement may move within an object is also assumed to
  be aligned: its offset from the start of the object is a multiple of the
  alignment of the pointer's target type, which is its size for scalars
  whose size is a power of two (and 1 for other scalars), the alignment of
  the elements for arrays, and the largest alignment of the members for
  structs and unions (1 if they are packed); a smaller alignment given with
  `__attribute__((aligned))` is used instead. The statement is thus assumed
  not to store pointers such as `(int *)((char *)a + 1)` for an `int` array
  `a`, although the processor may be able to access them. Pointers of type
  `char *` and `void *` may point to any byte. Objects that contain a packed
  struct or union, or a type whose given alignment is smaller than that of its
  members, are exempt: pointers may point to any byte in them. The
  assumption also applies to objects of unknown type, such as the objects
  behind pointers whose targets are unknown. Arbitrary positions are not used
  in general, as dereferencing a pointer that may point to them is costly
  (25 times slower for four pointers into an array of 256 `int`).
- The candidate values are only used if there are at most 64 of them
  (counting the pointer's own previous value), and only until the pointers
  that one statement restricts to their candidates have 65536 candidate
  values in total. Otherwise, the pointer is assigned an arbitrary value,
  and a warning is printed. Such a pointer may point to any object whose
  address is stored anywhere, to any reachable object of a compatible type,
  or be invalid: dereferencing it considers all these objects, which is slow
  if there are many, and the pointer checks of the dereference fail.
  Pointers in unions and in arrays of more than 64 elements, or of a size
  that is not constant, are assigned arbitrary values as well, and a warning
  is printed.
- Constant objects are not changed.
- Objects of static lifetime that the CPROVER library adds to the program
  (such as `optind` for `getopt`) are changed like the objects of the
  program. Objects whose names start with `__CPROVER_` hold CBMC's internal
  state (for example, the bookkeeping of dynamic memory) and are not
  changed, except the rounding mode, `__CPROVER_memory` (see above), and the
  objects of the library that stand for state the program can access:
  `__CPROVER_errno` (`errno`), `__CPROVER_passwd` (the result of `getpwnam`
  and `getpwuid`), and `__CPROVER_fpu_control_word` (the control word of
  `_controlfp`).
- Symbolic execution (`cbmc`) computes the reachable objects most
  precisely. The static analyses use their own pointer analyses: the value
  set analyses (as used by `goto-instrument`) and the reaching definitions and
  dependence graph (as used by `goto-analyzer`) follow pointers using their
  value sets, but do not track the contents of heap objects. The other
  abstract domains of `goto-analyzer` treat the statement as changing all
  variables (constant propagation: all objects of static lifetime and all
  address-taken variables). `--full-slice` does not slice programs that
  contain approximated inline assembly with pointer operands, a `"memory"`
  clobber, or no operands (basic assembly). The race check
  (`goto-instrument --race-check`) and the instrumentation of interrupt
  handlers (`--isr`) take the statement to write the reachable variables (all
  objects of static lifetime, if it may access arbitrary memory) found by the
  value set analysis. The objects that the static analyses take the
  statement to read and write (for the dependence graph, the race check, and
  `--isr`) do not include `__CPROVER_memory` and the placeholder objects of
  pointers whose targets are not known. The weak memory instrumentation
  (`--mm`) ignores the
  statement: its writes are not delayed, but become visible to other threads
  at once.
- In C++ code, the C++ front end discards the operands and clobbers of
  GCC-style statements. Such a statement is thus treated as basic assembly:
  its outputs are not written (neither by the approximation nor as
  described under Output Operands), and the objects its operands point to
  are changed only if they are objects of static lifetime or address-taken
  local variables. CBMC may hence prove properties of C++ code that fail
  when compiled.
- Atomicity and memory ordering of instructions that are not modeled are not
  modeled; such statements are not atomic and do not act as fences.
- A loop that retries an approximated statement until it succeeds, such as a
  spin lock that is acquired with `xchg` or `cmpxchg`, may retry arbitrarily
  often, as the result of each attempt is nondeterministic. Symbolic
  execution thus unwinds such loops up to the unwinding bound, and their
  unwinding assertions fail. Replace the functions that contain such loops
  by C models (for example, with `goto-instrument --remove-function-body`
  and a definition of the function without inline assembly).
- CBMC does not check whether the instructions are valid for the target
  architecture: for example, `sync` is modeled as a Power barrier regardless
  of the `--arch` option.
- CBMC has a single rounding mode, `__CPROVER_rounding_mode`, which applies
  to all floating-point operations, while x86 processors have one for x87
  operations (set by `fldcw`) and one for SSE operations (set by
  `ldmxcsr`). Both instructions set CBMC's rounding mode, and `fstcw`,
  `fnstcw`, and `stmxcsr` all read it. On x86-64, where `float` and `double`
  arithmetic uses SSE, `fldcw` thus changes how CBMC rounds these operations
  although the processor does not, and CBMC may prove properties that fail
  on hardware. C libraries set both control registers in `fesetround`.
- You can use `goto-instrument --show-goto-functions` (or
  `cbmc --show-goto-functions`) to inspect how an inline-assembly statement
  was translated.
