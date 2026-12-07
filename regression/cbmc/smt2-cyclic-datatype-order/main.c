// Regression test for https://github.com/diffblue/cbmc/issues/9190.
//
// When converting struct types to SMT2 datatypes (`--z3` / `--cvc5`),
// visiting a struct whose pointer, function-pointer, or union member
// transitively references an outer struct that embeds the first struct by
// value used to declare the outer datatype before the inner one, crashing
// with std::out_of_range (`map::at`).

struct Outer;

struct Inner
{
  struct Outer *parent;
};

struct Outer
{
  struct Inner inner;
};

struct Formatter;

struct VTable
{
  void (*write)(struct Formatter *);
};

struct FatPtr
{
  void *data;
  struct VTable *vtable;
};

struct Formatter
{
  struct FatPtr buf;
};

struct UnionHolder;

struct UnionInner
{
  struct UnionHolder *owner;
};

union InnerUnion
{
  struct UnionInner in;
  int tag;
};

struct UnionHolder
{
  union InnerUnion u;
  struct UnionInner direct;
};

struct ArrOuter;

struct ArrInner
{
  struct ArrOuter *back;
};

struct ArrOuter
{
  struct ArrInner items[2];
};

struct Inner nondet_inner(void);
struct FatPtr nondet_fatptr(void);
struct UnionInner nondet_union_inner(void);
struct ArrInner nondet_arr_inner(void);

int main(void)
{
  struct Inner a = nondet_inner();
  struct Inner b = a;
  __CPROVER_assert(b.parent == a.parent, "direct pointer cycle");

  struct FatPtr p = nondet_fatptr();
  struct FatPtr q = p;
  __CPROVER_assert(q.data == p.data, "vtable function-pointer cycle");

  struct UnionInner u1 = nondet_union_inner();
  struct UnionInner u2 = u1;
  __CPROVER_assert(u2.owner == u1.owner, "union-mediated cycle");

  struct ArrInner r1 = nondet_arr_inner();
  struct ArrInner r2 = r1;
  __CPROVER_assert(r2.back == r1.back, "array-mediated cycle");

  return 0;
}
