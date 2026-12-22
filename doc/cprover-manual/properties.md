[CPROVER Manual TOC](../)

# Automatically Generating Properties

## What is a "Property"?

We have mentioned *properties* several times so far, but we never
explained *what* kind of properties CBMC can verify. We cover
this topic in more detail in this section.

CBMC uses
[assertions](http://en.wikipedia.org/wiki/Assertion_(computing)) to
specify program properties. Assertions are properties of the state of
the program when the program reaches a particular program location.
Assertions are often written by the programmer using the `assert`
macro.

In addition to the assertions written by the programmer, assertions for
specific properties can also be generated automatically by CBMC, often
relieving the programmer from expressing properties that should hold in any
well-behaved program.

CBMC comes with an assertion generator, which performs a conservative [static
analysis](http://en.wikipedia.org/wiki/Static_code_analysis) to determine
program locations that potentially contain a bug.  Due to the imprecision of
the static analysis, it is important to emphasize that these generated
assertions are only *potential* bugs, and that the Model Checker first needs
to confirm that they are indeed genuine bugs.

The assertion generator can generate assertions for the verification of
the following properties:

-   **Buffer overflows.** For each array access, check whether the upper
    and lower bounds are violated.

-   **Pointer safety.** Search for `NULL`-pointer dereferences or
    dereferences of other invalid pointers.

-   **Memory leaks.** Check whether the program constructs dynamically
    allocated data structures that are subsequently inaccessible.

-   **Division by zero.** Check whether there is a division by zero in
    the program.

-   **Not-a-Number.** Check whether floating-point computation may
    result in [NaNs](http://en.wikipedia.org/wiki/NaN).

-   **Arithmetic overflow.** Check whether a numerical overflow occurs
    during an arithmetic operation.

-   **Undefined shifts.** Check for shifts with excessive distance.

We won't explain the properties in detail. Most of them
relate to behaviors that are left undefined by the respective language
semantics. For a discussion on why these behaviors are usually very
undesirable, read [this](http://blog.regehr.org/archives/213) blog post
by John Regehr.

All the properties described above are *reachability* properties. They
are always of the form

"*Is there a path through the program such that some property is
violated?*"

The counterexamples to such properties are always program paths. Users
of the Eclipse plugin can step through these counterexamples in a way
that is similar to debugging programs. The installation of this plugin
is explained [here](http://www.cprover.org/eclipse-plugin/).

## Using goto-instrument

The goto-instrument static analyzer operates on goto-binaries, which is
a binary representation of control-flow graphs. The goto-binary is
extracted from program source code using goto-cc, which is explained
[here](../goto-cc/). Given a goto-program, goto-instrument operates
as follows:

1.  A goto-binary is read in.
2.  The specified static analyses are performed.
3.  Any potential bugs found are transformed into corresponding
    assertions, and are added into the program.
4.  A new goto-binary (with assertions) is written to disc.

As an example, we begin with small C program we call `expr.c` (taken
from [here](http://www.spinroot.com/uno/)):

```C
int *ptr;

int main(void) {
  if (ptr)
    *ptr = 0;
  if (!ptr)
    *ptr = 1;
}
```

The program contains an obvious NULL-pointer dereference. We first
compile the example program with goto-cc and then instrument the
resulting goto-binary with pointer checks.

```
goto-cc expr.c -o in.gb   goto-instrument in.gb out.gb --pointer-check
```

We can now get a list of the assertions that have been generated:

```
goto-instrument out.gb --show-properties
```

Using CBMC on `out.gb`, we can obtain a counterexample
trace for the NULL-pointer dereference:

```
cbmc out.gb
```

The goto-instrument program supports these checks:

|Flag                          |  Check                                               |
|------------------------------|------------------------------------------------------|
| `--no-assertions`            |  ignore user assertions                              |
| `--bounds-check`             |  add array bounds checks                             |
| `--div-by-zero-check`        |  add division by zero checks                         |
| `--pointer-check`            |  add pointer checks                                  |
| `--pointer-primitive-check`  |  add pointer primitive checks                        |
| `--signed-overflow-check`    |  add arithmetic over- and underflow checks           |
| `--unsigned-overflow-check`  |  add arithmetic over- and underflow checks           |
| `--undefined-shift-check`    |  add range checks for shift distances                |
| `--nan-check`                |  add floating-point NaN checks                       |
| `--uninitialized-check`      |  add checks for reads of uninitialized locals (UB) |
| `--error-label label`        |  check that given label is unreachable               |

As all of these checks apply across the entire input program, we may wish to
disable or enable them for selected statements in the program.
For example, unsigned overflows can be expected and acceptable in certain
instructions even when elsewhere we do not expect them.
As of version 5.12, CBMC supports selectively disabling or enabling
automatically generated properties using pragmas.


CPROVER pragmas are handled using a stack:

- `#pragma CPROVER check push` pushes a new level on the pragma stack
- `#pragma CPROVER check disable "<name_of_check>"` adds a disable pragma
  at the top of the stack
- `#pragma CPROVER check enable "<name_of_check>"` adds a enable pragma
  at the top of the stack
- an `enable` or `disable` pragma for a given check present at the top level
  of the stack shadows other pragmas for the same in lower levels of the stack
- adding both `enable` and `disable` pragmas for a same check in a same level
  of the stack creates a PARSING_ERROR.
- `#pragma CPROVER check pop` pops a level in the stack and restores the state
  of pragmas at the sub level

For example, for unsigned overflow checks, use

```
unsigned foo(unsigned x)
{
#pragma CPROVER check push
#pragma CPROVER check enable "unsigned-overflow"
  // unsigned overflow check apply here
  x = x + 1;
#pragma CPROVER check pop
  // unsigned overflow checks do not apply here
  x = x + 2;
```

```
unsigned foo(unsigned x)
{
#pragma CPROVER check push
#pragma CPROVER check enable "unsigned-overflow"
#pragma CPROVER check enable "signed-overflow"
  // unsigned and signed overflow check apply here
  x = x + 1;
#pragma CPROVER check push
#pragma CPROVER check disable "unsigned-overflow"
  // only signed overflow check apply here
  x = x + 2;
#pragma CPROVER check pop
  // unsigned and signed overflow check apply here
  x = x + 3;
#pragma CPROVER check pop
  // unsigned overflow checks do not apply here
  x = x + 2;
```

```
unsigned foo(unsigned x)
{
#pragma CPROVER check push
#pragma CPROVER check enable "unsigned-overflow"
#pragma CPROVER check enable "signed-overflow"
  // unsigned and signed overflow check apply here
  x = x + 1;
#pragma CPROVER check push
#pragma CPROVER check disable "unsigned-overflow"
#pragma CPROVER check enable "unsigned-overflow"
  // PARSING_ERROR Found enable and disable pragmas for unsigned-overflow-check
  x = x + 2;
#pragma CPROVER check pop
  x = x + 3;
#pragma CPROVER check pop
  x = x + 2;
```

### Flag --uninitialized-check

The `--uninitialized-check` flag adds assertions that detect reads of
uninitialized local variables that constitute undefined behavior in C.
This has been the case since C90; the wording below is from C11
§6.3.2.1p2. The standard states that behavior is
undefined when reading an object of automatic storage duration that
"could have been declared with the register storage class (never had
its address taken)" and "is uninitialized (not declared with an
initializer and no assignment to it has been performed prior to use)."

The check works by inserting shadow boolean variables that track whether
each local variable has been assigned a value. An assertion is added
before each read to verify the variable has been initialized.

**What is checked:**
- Scalar local variables (int, float, pointers, etc.)
- Struct members (recursive per-member tracking)
- Array elements (per-element for constant-size arrays up to 64 elements)
- Symbolic array indices (conservative: all elements must be initialized)
- Union variables (any member write initializes the whole union)
- Heap allocations (via pointer init flags)

**What is not checked (by design, per C11 §6.3.2.1p2):**
- Local variables whose address has been taken ("dirty" variables) — reading
  these yields an indeterminate value, which is not undefined behavior
- Static-lifetime variables (zero-initialized by the C runtime)

**Note:** This check is not enabled by default. It may become a default
check in a future version of CBMC. To enable it, pass
`--uninitialized-check` on the command line. The check can also be
controlled per-statement using CPROVER pragmas:

```c
#pragma CPROVER check push
#pragma CPROVER check enable "uninitialized-check"
int x;
int y = x; // will generate an assertion
#pragma CPROVER check pop
```

### Flag --nan-check limitations

Please note that `--nan-check` flag is adding not-a-number checks only for
generation of NaN value. Current implementation of `--nan-check` flag is not
providing checks for propagation of NaN values. Generating assertions on type
casting or structure/union member access is unsupported and such operation
will not be examined.

For example:

```
float f = 0.0/0.0; // will generate NaN - CBMC will add assertion
float g = NAN+0.0; // propagation of NaN value - no assertion generated
```

### Evaluation order

The C standard leaves the order in which the operands of most operators, and
the arguments of a function call, are evaluated unspecified, and the order
may differ between two evaluations of the same expression. CBMC evaluates
each expression in one fixed order. Programs whose behaviour depends on the
evaluation order may thus behave differently when compiled, as in this
example:

```C
int b = 0;
int f(void) { b = 1; return 0; }
int main() { return 10 / b + f(); }
```

CBMC calls `f` first and hence does not report the division by zero that
occurs when a compiler evaluates `10 / b` first.

The option `--evaluation-order-strict` (of `cbmc` and `goto-cc`) still
executes each expression in one order, and checks that any two of its
evaluations whose order the standard leaves open do not conflict. Two
evaluations conflict when one of them writes memory that the other one reads
or writes, counting all accesses (also those of the functions they call, and
writes that are later undone), or when one of them ends the execution
(`exit`, `abort`, or an assumption that does not hold) while the other one is
unordered with it; an evaluation that only reads variables that are not
volatile does not count for this, as ending the execution before it changes
nothing. When no conflict is reported on a path, every order that
the standard permits executes the same steps with the same values on that
path, within the limitations listed below, so the one order covers all of
them, including all undefined behaviour of the kind of `i++ + i` and
`i = i++`. In the example above, the read of `b` conflicts with the write of
`b` in `f`.

The check is deliberately stricter than the standard, as the name of the
option says: it reports every conflict between evaluations whose order is
open, not only those whose behaviour is undefined. It thus also reports

- conflicts between function calls, whose order is unspecified but whose
  behaviour is defined, as in `f() + g()` where `f` writes a global variable
  that `g` reads, and
- conflicts that do not change the result, as in `f() + f()` where `f` sets
  a global variable to 1.

A reported conflict means that the order of evaluation may matter, not that
it does. Within the limitations listed below, a program that passes the check
does not depend on the order.

Accesses are tracked byte by byte:
writing `a[0]` does not conflict with reading `a[1]`, but writing one byte of
an `int` conflicts with reading the `int`. Accesses to bit-fields count as
accesses to the whole object. Deallocating an object counts as a write to it,
and reading a volatile object counts as a write. Operands whose evaluation is
sequenced by `&&`, `||`, `?:`, and the comma operator, and statement
expressions, are one evaluation each. Integer addresses, such as
`(int *)0x1000`, are compared like the bytes of one object at the integer as
offset, as in CBMC's memory model, so accesses through two different integer
addresses do not conflict unless their bytes overlap. An access through a
pointer that does not point to an object (an invalid pointer, for instance one
returned by a function without a body) may be to any variable whose address
the program takes: it conflicts with every access to such a variable, and every
access through a pointer, of an evaluation unordered with it, unless both are
reads. Whether such a dereference is valid is checked by `--pointer-check`,
not by this option. Violations, and expressions that the check does not
support, are reported as properties of class `evaluation-order`.

Evaluations that a static analysis shows to conflict with no evaluation
unordered with them are executed without checks. The analysis takes the
functions they call into account, and counts an access through a pointer as
an access to any memory. So expressions whose evaluations access disjoint
variables directly cost the same as without the option. The message
`Evaluation-order strict check: the static footprints of k of n
evaluation(s) ...` reports how many evaluations this applies to.

The accesses of the remaining evaluations are tracked in one of two ways:

- By default, through a *witness byte*: one byte of memory is chosen
  nondeterministically before the program starts, and ghost code records
  which evaluations have read and written it. As any byte may be chosen, a
  conflict on any byte fails the check for some choice, as for CBMC's checks
  of dead and deallocated objects. The cost grows with the number of accesses
  within these evaluations, including the accesses of the functions they
  call.
- With `--evaluation-order-strict-symex` (an option of `cbmc`, given instead
  of `--evaluation-order-strict`), symbolic execution records which bytes of
  which objects each evaluation accesses, and compares each access with those
  of the evaluations unordered with it. Accesses to different objects, and
  accesses to one object at offsets that symbolic execution knows, are
  decided at that point. Only accesses to one object at offsets that depend
  on inputs (such as `a[i]` and `a[j]`), and accesses through pointers with
  several possible targets, yield conditions for the solver.

Both report the same conflicts. Which one is faster depends on the program:
symbolic execution decides accesses to different objects, and at offsets that
it knows, by itself, while the witness byte is faster when many accesses are
at offsets that depend on inputs, as in a recursive sort of an array.

For both, an access at the null address (as
in `*p` or `p[0]` with `p` null) accesses no memory: the dereference is
undefined in any order, and `--pointer-check` reports it. A member or element
at a nonzero offset from a null pointer (`p->x`, `p[1]`) is at an integer
address, as described above, except for bit-fields, which count as accesses
to the whole object and thus access no memory through a null pointer.

The option takes effect when converting C source code to a goto program: when
using `goto-cc` to compile goto binaries, pass it to `goto-cc`; `cbmc` then
checks the binaries without the option, or with
`--evaluation-order-strict-symex` to track the accesses in symbolic execution.
The option applies to C code only; see the limitations for the functions in
C++ files that the C++ front end converts as C.

The check is a prototype with these limitations:

- The state of the CPROVER library (variables with the `__CPROVER_` prefix)
  is not tracked. Conflicts through it are not reported: an evaluation that
  sets the rounding mode with `fesetround` and one that does floating-point
  arithmetic, and two allocations whose addresses are compared.
- Assumptions within the models of the built-in library are only checked
  when they always fail (as in `exit` and `abort`). This is sound only if
  the other assumptions of the models can be satisfied from every state.
- Input and output (such as `printf`) are not tracked.
- Two reads of volatile objects within one operand that has no other side
  effects, as in `v + v` with `v` volatile, are one evaluation and are not
  checked against each other.
- In C++ files, `main` and the functions with `extern "C"` linkage are
  converted as C, and their expressions are checked with the rules of C. So a
  conflict may be reported where C++ fixes the order, as for the clauses of a
  braced initializer list.
- Paths that are cut by loop unwinding are only covered with
  `--unwinding-assertions`. Loops with an empty body (as in `for(;;);`),
  which symbolic execution turns into assumptions, are only covered with
  `--no-self-loops-to-assumptions`.
- Expressions with more than 64 evaluations, and expressions with a statement
  expression that may jump out of them (by `return`, `goto`, `break` or
  `continue`) fail a property instead of being checked.
- Programs with several threads are not supported: the ghost state of the
  witness byte and the log of symbolic execution are not kept per thread.
- With `--cover`, which turns assertions into assumptions, a conflict does not
  cut the path: the checks choose a byte (the witness byte, and in symbolic
  execution a witness offset for accesses at offsets that depend on inputs)
  nondeterministically, and the solver may choose one outside the conflict.
  CBMC's check for dereferences of dead objects, which chooses the dead object
  in the same way, behaves alike.

### Generating function bodies

Sometimes implementations for called functions are not available in the goto
program, or it is desirable to replace bodies of functions with certain
predetermined stubs (for example to confirm that these functions are never
called, or to indicate that these functions will never return). For this purpose
goto-instrument provides the `--generate-function-body` option, that takes a
regular expression (in [ECMAScript
syntax](http://en.cppreference.com/w/cpp/regex/ecmascript)) that describes the names of
the functions to generate. Note that this will only generate bodies for
functions that do not already have one; If one wishes to replace the body of a
function with an existing definition, the `--remove-function-body` option can be
used to remove the body of the function prior to generating a new one.

The shape of the stub itself can be chosen with the
`--generate-function-body-options` parameter, which can take these values:

| Option                      | Result                                                      |
|-----------------------------|-------------------------------------------------------------|
| `nondet-return`             | Do nothing and return a nondet result (this is the default) |
| `assert-false`              | Make the body contain an assert(false)                      |
| `assume-false`              | Make the body contain an assume(false)                      |
| `assert-false-assume-false` | Combines assert-false and assume-false                      |
| `havoc`                     | Set the contents of parameters and globals to nondet        |

The various combinations of assert-false and assume-false can be used to
indicate that functions shouldn't be called, that they will never return or
both.

Example: We have a program like this:

```C
// error_example.c
#include <stdlib.h>

void api_error(void);
void internal_error(void);

int main(void)
{
  int arr[10] = {1,2,3,4,5, 6, 7, 8, 9, 10};
  int sum = 0;
  for(int i = 1; i < 10; ++i)
  {
    sum += arr[i];
  }
  if(sum != 55)
  {
    // we made a mistake when calculating the sum
    internal_error();
  }
  if(rand() < 0)
  {
    // we think this cannot happen
    api_error();
  }
  return 0;
}
```

Now, we can compile the program and detect that the error functions are indeed
called by invoking these commands:

```
goto-cc error_example.c -o error_example.gb
# Replace all functions ending with _error
# (Excluding those starting with __)
# With ones that have an assert(false) body
goto-instrument error_example.gb error_example_replaced.gb \
  --generate-function-body '(?!__).*_error' \
  --generate-function-body-options assert-false
cbmc error_example_replaced.gb
```

This generates the following output:

```
** Results:
error_example.c function api_error
[api_error.assertion.1] line 4 assertion false: FAILURE

error_example.c function internal_error
[internal_error.assertion.1] line 5 assertion false: FAILURE

** 2 of 2 failed (2 iterations)
VERIFICATION FAILED
```

Without the instrumentation step we would have seen
"VERIFICATION SUCCESSFUL".

The havoc option takes further parameters `globals` and `params` with this
syntax: `havoc[,globals:<regex>][,params:<regex>]` (where the square brackets
indicate an optional part). The regular expressions have the same format as the
those for the `--generate-function-body` option and indicate which globals and
function parameters should be set to nondet. All regular expressions require
exact matches (i.e. the regular expression `a|b` will match 'a' and 'b' but not
'adrian' or 'bertha').

Example: With a C program like this

```C
struct Complex {
  double real;
  double imag;
};

struct Complex AGlobalComplex;
int do_something_with_complex(struct Complex *complex);
```

And the command line

```
goto-instrument in.gb out.gb
  --generate-function-body do_something_with_complex
  --generate-function-body-options
    'havoc,params:.*,globals:AGlobalComplex'
```

The goto code equivalent of the following will be generated:

```C
int do_something_with_complex(struct Complex *complex)
{
  if(complex)
  {
    complex->real = nondet_double();
    complex->imag = nondet_double();
  }
  AGlobalComplex.real = nondet_double();
  AGlobalComplex.imag = nondet_double();
  return nondet_int();
}
```

A note on limitations: Because only static information is used for code
generation, arrays of unknown size and pointers will not be affected by this.
Which means that for code like this:

```C
struct Node {
  int val;
  struct Node *next;
};

void do_something_with_node(struct Node *node);
```

Code like this will be generated:

```C
void do_something_with_node(struct Node *node)
{
   if(node)
   {
     node->val = nondet_int();
     node->next = nondet_0();
   }
}
```

Note that no attempt to follow the `next` pointer is made. If an array of
unknown (or 0) size is encountered, a diagnostic is emitted and the array is not
further examined.

Some care must be taken when choosing the regular expressions for globals and
functions. Names starting with `__` are reserved for internal purposes; For
example, replacing functions or setting global variables with the `__CPROVER`
prefix might make analysis impossible. To avoid doing this by accident, negative
lookahead can be used. For example, `(?!__).*` matches all names not starting
with `__`.
