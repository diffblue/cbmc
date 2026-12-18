# Quantifiers {#contracts-quantifiers}

Back to @ref contracts-user

@tableofcontents

## Syntax

```c
__CPROVER_forall { *type* *identifier*; *boolean expression* }
__CPROVER_exists { *type* *identifier*; *boolean expression* }
```

Quantified expressions with arbitrary Boolean expressions are supported with an SMT backend.
The SAT backend expands a quantifier whose range has _constant_ lower and upper bounds: a universal
quantifier (`__CPROVER_forall`) becomes a conjunction and an existential quantifier (`__CPROVER_exists`)
a disjunction over each value within the bounds. Such quantifiers have the form

```
__CPROVER_forall { *id* *type*; *range* ==> *boolean expression* }
__CPROVER_exists { *id* *type*; *range* && *boolean expression* }
```

where `*range*` is an expression of the form

```
*lower bound* <= *id* && *id* < *upper bound*
```

where `*lower bound*`and `*upper bound*` are constants.
The bound predicates could be strict (e.g., `*lower bound* < *id*`),
or non-strict (e.g., `*upper bound* <= *id*`).

The SAT backend constrains any other quantifier, such as one whose bounds depend on a variable,
instead of expanding it. A `__CPROVER_forall` can only be false if its body is false at a fresh
value of the bound variable (a witness), and it can only be true if its body holds at each index
at which the rest of the formula reads the arrays that the body reads (`__CPROVER_exists` is the
dual). The witness makes this sound: an asserted quantifier that does not hold is reported. The
indices can be too few to prove a property that needs an assumed quantifier at an index that the
formula does not read, which shows as a spurious failure. An SMT backend, or a constant range as
shown below, avoids such failures.


## Semantics

For `__CPROVER_forall` all `*type*` values for `*identifier*` must satisfy
`*boolean expression*`.

```c
int foo(int *arr, int len)
  /* ... */
  __CPROVER_ensures(__CPROVER_forall {
    int i;
    (0 <= i && i < len) ==> arr[i] == 0
  })
{
  /* every element in arr must be set to 0 */
}
```

For `__CPROVER_exists` some (at least one) `*type*` value for `*identifier*`
must satisfy `*boolean expression*`.

```c
int bar(int *arr, int len)
  __CPROVER_requires(__CPROVER_exists {
    int i;
    (0 <= i && i < len) && arr[i] == 1
  })
  /* ... */
{
  /* at least one element in arr must be set to 1 */
}
```

Since `len` is not constant, the SAT backend constrains the quantifiers above as described.
If a constant maximum upper bound, say `MAX_LEN`, is known,
then the following variant has constant bounds, which the SAT backend expands
(it is equivalent to the original only when `len <= MAX_LEN`):

```c
int foo_sat(int *arr, int len)
  /* ... */
  __CPROVER_ensures(__CPROVER_forall {
    int i;
    (0 <= i && i < MAX_LEN) ==>
      (i < len ==> arr[i] == 0)
  })
{
  /* every element in arr must be set to 0 */
}

int bar_sat(int *arr, int len)
  __CPROVER_requires(__CPROVER_exists {
    int i;
    (0 <= i && i < MAX_LEN) &&
      (i < len && arr[i] == 1)
  })
  /* ... */
{
  /* at least one element in arr must be set to 1 */
}
```

## Additional Resources

- @ref contracts-functions
  - @ref contracts-requires-ensures
  - @ref contracts-assigns
  - @ref contracts-frees
- @ref contracts-loops
  - @ref contracts-loop-invariants
  - @ref contracts-decreases
  - @ref contracts-assigns
  - @ref contracts-frees
- @ref contracts-memory-predicates
- @ref contracts-function-pointer-predicates
- @ref contracts-history-variables
- @ref contracts-quantifiers
