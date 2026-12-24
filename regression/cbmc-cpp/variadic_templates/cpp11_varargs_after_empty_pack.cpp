// N5008 [dcl.fct]/24: `B...` with B a non-pack template parameter is
// B followed by C varargs.  The call o(0UL, 1L) deduces F and B from the
// arguments; the unrelated trailing template pack R is deduced empty
// ([temp.arg.explicit]/4), and the varargs parameter remains.
extern "C" void __CPROVER_assert(bool, const char *);
struct op
{
  template <class F, class B, class... R>
  int operator()(F, B...)
  {
    return 7;
  }
};
int main()
{
  op o;
  __CPROVER_assert(o(0UL, 1L) == 7, "trailing pack param deduction");
  return 0;
}
