struct empty
{
};
struct with_empty
{
  unsigned char a[4];
  struct empty z[2];
  unsigned char b[4];
};

int main(void)
{
  unsigned char buf[8];
  unsigned i;
  __CPROVER_assume(i < 8);
  buf[i] = 0x5a;
  struct with_empty *p = (struct with_empty *)buf;
  struct with_empty s = *p;
  __CPROVER_assert(s.b[0] == buf[4], "b0");
  return 0;
}
