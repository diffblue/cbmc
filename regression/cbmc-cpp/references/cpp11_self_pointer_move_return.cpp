// N5008 [class.copy.elision] + [class.copy.ctor]: returning a local by
// value materializes the result via the move constructor (possibly
// elided -- but elision must behave AS IF the constructor chain ran).
// For a class whose invariant ties a pointer member to its own buffer
// (the SSO small-string shape: libstdc++ basic_string's _M_p /
// _M_local_buf), the move constructor REBASES the pointer to the
// destination's buffer when the source is self-pointing.
//
// A bitwise relocation of the returned object through the return-value
// mechanism would break a move constructor that CONDITIONALLY overwrites
// the rebased pointer (as every SSO move constructor does): the pointer
// would target the return-value temporary's buffer (a dead object).
// Compilers construct the result directly into caller-provided storage
// (guaranteed copy elision as real ABIs implement it, Itanium: sret) with
// [expr.prim.id.unqual]/12, 15 implicit move at the return site.
//
// g++/clang++ verify at runtime.
extern "C" void __CPROVER_assert(bool, const char *);

struct S
{
  char buf[1];
  char *p;
  S() : p(buf)
  {
  }
  S(S &&o) : p(buf)
  {
    if(o.p != o.buf) // source held an external buffer:
      p = o.p;       // steal it; otherwise keep the rebased self-pointer
  }
};

S make()
{
  S s;
  return s;
}

int main()
{
  S t = make();
  __CPROVER_assert(t.p == t.buf, "self-pointer rebased to destination");
  return 0;
}
