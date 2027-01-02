typedef int v4si __attribute__((vector_size(16)));

int main(void)
{
  long long g = 0x100000001LL;
  v4si v = {0, 1, 2, 3};
  // GCC rejects the conversion of g to v4si, which Clang truncates
  v4si r = g << v;
  __CPROVER_assert(
    r[0] == 1 && r[1] == 2 && r[2] == 4 && r[3] == 8, "truncated scalar");
  return 0;
}
