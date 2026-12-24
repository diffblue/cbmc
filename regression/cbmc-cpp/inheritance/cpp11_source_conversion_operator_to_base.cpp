// N5008 [over.match.copy]/1: when copy-initializing a class type T from an
// expression of class type S, a (non-explicit) conversion function of S is a
// candidate when it yields a type "whose cv-unqualified version is the same as
// T or is a derived class thereof".  Here S has `operator D()` and D derives
// from B (the target), so `B b = s;` is well-formed: s.operator D() produces a
// D prvalue, and B is then initialized from it by the derived-to-base copy
// (slicing).  g++ and clang++ accept it; b.x == 13.
//
// Accepting it requires converting the D prvalue returned by the conversion
// function to the target base B (a derived-to-base initialization).  A
// standard conversion sequence from the operator's result to B does not model
// that initialization, so requiring one rejects the candidate.
//
// Non-vacuous: assertion 2 ("WRONG") must FAIL.

extern "C" void __CPROVER_assert(int, const char *);

struct B
{
  int x;
  B(int v) : x(v)
  {
  }
};

struct D : B
{
  D(int v) : B(v)
  {
  }
};

struct S
{
  operator D() const
  {
    return D(13);
  }
};

int main()
{
  S s;
  B b = s; // s.operator D() -> D, then derived-to-base init of B
  __CPROVER_assert(b.x == 13, "operator D() then D->B slicing works");
  __CPROVER_assert(b.x != 13, "WRONG must FAIL");
  return 0;
}
