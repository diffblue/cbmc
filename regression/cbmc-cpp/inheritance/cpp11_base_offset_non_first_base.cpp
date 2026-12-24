// Derived-to-base conversion for a NON-FIRST base whose data is declared by a
// further base of its own.
//
// `D : A, C` places the second base `C` at a non-zero offset (after `A`).
// `C`'s only data member is `B::b`, inherited from C's own base `B`; C's only
// own member is its destructor, which has no per-object storage.  N5008
// [intro.object]/[class.derived]: a non-virtual base subobject occupies a
// contiguous region, so `static_cast<C&>(d)` must designate the C subobject
// inside `d`, which starts at its first data member.
//
// Non-vacuous: assertion 3 (a wrong value) must FAIL.  The operand `v` is
// nondet so the passing assertions are not constant-folded.

extern "C" void __CPROVER_assert(int, const char *);
extern int nondet_int(void);

struct A
{
  int a;
};
struct B
{
  int b;
};
struct C : B
{
  ~C()
  {
  }
};
struct D : A, C
{
};

int main()
{
  D d;
  int v = nondet_int();
  static_cast<A &>(d).a = 111;
  static_cast<C &>(d).b = v; // write through the non-first base C
  __CPROVER_assert(d.b == v, "value written via non-first base C reads back");
  __CPROVER_assert(static_cast<A &>(d).a == 111, "first base A unaffected");
  __CPROVER_assert(d.b == v + 1, "WRONG (must FAIL)");
  return 0;
}
