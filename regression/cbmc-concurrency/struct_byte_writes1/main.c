struct S
{
  int a;
  char b[4];
} s;

_Bool done;

void set_last()
{
  s.b[3] = 1;
  done = 1;
}

int main()
{
__CPROVER_ASYNC_1:
  set_last();
  int v;
  // writes the bytes 2 to 5 of s (the upper half of s.a, s.b[0], s.b[1])
  // through a cast pointer, never s.b[3]
  *(int *)((char *)&s + 2) = v;
  __CPROVER_assume(done);
  __CPROVER_assert(s.b[3] == 1, "the other thread's write is kept");
  return 0;
}
