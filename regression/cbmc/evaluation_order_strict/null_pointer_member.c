struct S
{
  char pad;
  int x;
};

struct S *p;

int write_member(void)
{
  p->x = 1;
  return 0;
}

int main(void)
{
  // p is null, so p->x is at an integer address (the offset of x), as in
  // CBMC's pointer encoding: both writes access the same bytes there
  return write_member() + write_member();
}
