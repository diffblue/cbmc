char *getenv(const char *);

int main()
{
  char buf[16];
  buf[0] = 1;
  buf[1] = 0;
  __CPROVER_assume(__CPROVER_is_cstring(buf));

  char *e = getenv("X");
  if(e == 0)
    return 0;

  char c = e[0];
  buf[0] = c + 1;

  // getenv returns a fresh object, which is not buf
  __CPROVER_assert(e[0] == c, "property 1");
  return 0;
}
