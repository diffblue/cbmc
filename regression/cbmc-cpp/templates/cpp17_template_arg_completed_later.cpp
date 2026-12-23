// A class template instantiated with a then-INCOMPLETE argument type
// in a declaration-only context ([temp.inst]/2 requires no
// instantiation there), where the argument type is COMPLETED later
// and the specialization is then genuinely used.  The later use is a
// new point of instantiation with the complete type ([temp.point]),
// so g++ and clang++ accept and the program verifies at runtime.
// The specialization must therefore have the complete base when it is
// used.  cpp17_template_arg_completed_later_ctor is the variant whose
// constructor has a base mem-initializer (renamedt shape);
// cpp17_incomplete_template_arg_decl is the declaration-only case.
extern "C" void __CPROVER_assert(bool, const char *);

class ssa_exprt;

template <typename T>
struct renamedt : T
{
};

renamedt<ssa_exprt> f(const ssa_exprt &);

class ssa_exprt
{
public:
  int level;
};

renamedt<ssa_exprt> f(const ssa_exprt &e)
{
  renamedt<ssa_exprt> r;
  r.level = e.level;
  return r;
}

int main()
{
  ssa_exprt e;
  e.level = 3;
  auto r = f(e);
  __CPROVER_assert(r.level == 3, "instance re-elaborated when completed");
  return 0;
}
