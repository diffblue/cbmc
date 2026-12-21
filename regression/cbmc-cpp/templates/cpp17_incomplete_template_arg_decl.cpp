// A class template with an INCOMPLETE argument type used only in a
// function DECLARATION.  [temp.inst]/2: a declaration that is not a
// definition does not require the class template specialization to be
// instantiated, so `renamedt<ssa_exprt>` with the merely
// forward-declared ssa_exprt is valid (g++ and clang++ accept).  The
// constructor and its mem-initializer naming the incomplete base belong to
// a specialization that is never instantiated, so they are never checked
// ([temp.inst]/3.1).  Distilled from goto-symex/renamed.h +
// renaming_level.h (the symex_level0 friend declaration); every TU that
// includes goto_symex_state.h contains this shape.
extern "C" void __CPROVER_assert(bool, const char *);

class ssa_exprt;

template <typename underlyingt>
struct renamedt : private underlyingt
{
  explicit renamedt(underlyingt value) : underlyingt(value)
  {
  }
};

renamedt<ssa_exprt> symex_level0(const ssa_exprt &);

int main()
{
  __CPROVER_assert(true, "trivial");
  return 0;
}
