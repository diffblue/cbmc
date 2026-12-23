// Header-free reproducer reduced from cpp17_goto_symex_state_header: a
// class template containing an ANONYMOUS STRUCT (a GNU/MSVC extension in
// C++) whose member has the (ctor-only) element type, named via a member
// alias (vector<symbol_exprt>).  No default constructor of the element
// type is needed.  g++/clang++ accept and run clean.
extern "C" void __CPROVER_assert(bool, const char *);

template <typename _Tp>
struct vector
{
  struct
  {
    _Tp _M_val;
  };
};
struct nullary_exprt
{
};
struct symbol_exprt : nullary_exprt
{
  symbol_exprt(int)
  {
  }
  using variablest = vector<symbol_exprt>;
};

int main()
{
  symbol_exprt s(1);
  (void)s;
  __CPROVER_assert(true, "anonymous-struct member of ctor-only type");
  return 0;
}
