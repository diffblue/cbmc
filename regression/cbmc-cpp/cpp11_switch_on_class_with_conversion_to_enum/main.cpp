struct token
{
  using kindt = enum { NONE, OPEN, CLOSE };
  kindt kind = NONE;
  operator kindt() const
  {
    return kind;
  }
};
enum class color
{
  red,
  green
};
struct paint
{
  operator color() const
  {
    return color::green;
  }
};
int classify(token t)
{
  switch(t)
  {
  case token::OPEN:
    return 1;
  case token::CLOSE:
    return 2;
  default:
    return 0;
  }
}
int main()
{
  token t;
  t.kind = token::CLOSE;
  __CPROVER_assert(classify(t) == 2, "switch on a class with a conversion");
  int r = 0;
  switch(paint{})
  {
  case color::green:
    r = 5;
    break;
  default:
    break;
  }
  __CPROVER_assert(r == 5, "conversion to a scoped enumeration");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
