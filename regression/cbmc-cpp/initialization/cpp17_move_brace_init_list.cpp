// N5008 [expr.call], [basic.lval]: a call of a function whose return
// type is an rvalue reference, such as std::move(a), is an xvalue of the
// referenced type, which initializes a by-value parameter (through its
// copy or move constructor) or binds to a T&& parameter.  It must be
// dereferenced exactly once: a second implicit dereference fails with
// "operand of unary * is not a pointer, but got 'struct T'".  CBMC's own
// sources use this shape in
// `multi_ary_exprt(_id, std::move(_type), {std::move(_op0), ...})'.

#include <utility>

struct expr_t
{
  int x;
};

void take_by_value(expr_t e)
{
  (void)e;
}

void take_rvalue_ref(expr_t &&e)
{
  (void)e;
}

int main()
{
  expr_t a;
  // The xvalue std::move(a) initializes the by-value parameter.
  take_by_value(std::move(a));
  // Same for a function taking T&& directly.
  take_rvalue_ref(std::move(a));
  return 0;
}
