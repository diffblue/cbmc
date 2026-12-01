// A conditional expression one of whose operands is a throw-expression has
// the type and value category of the other operand.
struct E
{
};
struct S
{
  int v;
};
const S a{1};
const S b{2};

int pick_int(int i)
{
  const int x = 1, y = 2;
  const int r = i == 0 ? x : i == 1 ? y : throw E{};
  return r;
}
int pick_class(int i)
{
  const S r = i == 0 ? a : i == 1 ? b : throw E{};
  return r.v;
}
int first_throws(int i)
{
  int y = 3;
  return i != 1 ? throw 1 : y;
}
const S *address_of_result(int i)
{
  return &(i == 1 ? b : throw E{});
}
int caught(int i)
{
  try
  {
    return pick_int(i);
  }
  catch(E &)
  {
    return -1;
  }
}

int main()
{
  __CPROVER_assert(pick_int(1) == 2, "int operand");
  __CPROVER_assert(pick_class(1) == 2, "class operand");
  __CPROVER_assert(first_throws(1) == 3, "throw as the second operand");
  __CPROVER_assert(address_of_result(1) == &b, "lvalue result");
  __CPROVER_assert(caught(5) == -1, "thrown");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
