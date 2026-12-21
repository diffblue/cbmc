// [class.member.lookup]/4: a member declared in a derived class hides a
// same-named member of a base class.  An unqualified call to `check` from
// inside nullary_exprt finds only nullary_exprt::check, even though the
// argument's class type (exprt) declares a `check` of the same signature,
// which argument-dependent lookup might otherwise add.  The pattern is that
// of nullary_exprt::validate in CBMC's std_expr.h.

int called = 0;

struct exprt
{
  static void check(const exprt &, int = 0)
  {
    called = 1;
  }
};

struct expr_protectedt : public exprt
{
};

struct nullary_exprt : public expr_protectedt
{
  // Same signature as exprt::check; hides it within nullary_exprt.
  static void check(const exprt &expr, int vm = 0)
  {
    (void)expr;
    (void)vm;
    called = 2;
  }

  static void validate(const exprt &expr, int vm = 0)
  {
    check(expr, vm);
  }
};

int main()
{
  exprt e;
  nullary_exprt::validate(e);
  __CPROVER_assert(called == 2, "derived-class check called");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
