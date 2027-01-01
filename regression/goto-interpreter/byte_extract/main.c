union U {
  int x;
  char c[sizeof(int)];
};

int main()
{
  union U u;
  // make the lowest and highest byte 1, and the second byte 2
  u.x = 1 | (2 << 8) | (1 << (sizeof(int) * 8 - 8));
  int i = u.x;
  char c0 = u.c[0];
  char c1 = u.c[1];
  char c2 = u.c[2];
  char c3 = u.c[3];

  __CPROVER_assert(u.c[0] == 1, "");
  __CPROVER_assert(u.c[1] == 2, "");

  return 0;
}
