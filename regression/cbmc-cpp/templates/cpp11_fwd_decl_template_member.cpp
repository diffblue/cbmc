// N5008 [temp.inst]/2 with [temp.point]: a class template specialization is
// implicitly instantiated -- and thus completed -- only from a *definition* of
// the template, at a point where its completeness is required.  Referencing a
// specialization while the template is merely forward-declared (e.g. as a
// by-value function parameter in a *declaration*, which does not require a
// complete type) must not fix the specialization's members prematurely.
//
// Here `S<char>` is referenced by `other`'s parameter while `S` is only
// forward-declared, then `S` is defined with a `read()` member.  The call
// `g_in.read()` must resolve to that member.  g++ and clang++ accept this.
//
// The early reference must not produce an empty but complete class that
// hides the later definition's members.  Reduced from a preprocessed
// <istream> translation unit, where <iosfwd> forward-declares
// std::basic_istream before <istream> defines it.
//
// assertion.2 provides non-vacuity (it must FAIL).

extern "C" void __CPROVER_assert(int, const char *);

template <typename>
struct S;

void other(S<char>); // references S<char> while S is only forward-declared

template <typename>
struct S
{
  int read()
  {
    return 7;
  }
};

S<char> g_in;

int main()
{
  __CPROVER_assert(g_in.read() == 7, "member from later definition resolves");
  __CPROVER_assert(g_in.read() != 7, "WRONG must FAIL");
  return 0;
}
