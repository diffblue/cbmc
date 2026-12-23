struct pair
{
  int x, y;
};
struct pair s;
struct pair *ps = &s;
int set_x(void)
{
  ps->x = 1;
  return 0;
}
int get_y(void)
{
  return s.y;
}
int main(void)
{
  // s.x and s.y are different objects, accessed directly and through a
  // pointer
  int r = set_x() + get_y();
  __CPROVER_assert(r == 0, "r == 0");
  return 0;
}
