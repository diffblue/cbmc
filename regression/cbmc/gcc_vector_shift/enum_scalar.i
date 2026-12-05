typedef int v4si __attribute__((vector_size(16)));
enum e
{
  E0,
  E1
};

int main(void)
{
  enum e x = E1;
  v4si v = {0, 1, 2, 3};
  // GCC rejects a scalar of enumeration type, which Clang promotes to int
  v4si r = x << v;
  __CPROVER_assert(
    r[0] == 1 && r[1] == 2 && r[2] == 4 && r[3] == 8, "enumeration scalar");
  return 0;
}
