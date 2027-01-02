typedef int v4si __attribute__((vector_size(16)));

int main(void)
{
  v4si v = {-4, 4, 8, 16};
  _Bool b = 1;
  // GCC rejects a shift count of type _Bool, which Clang promotes to int
  v >>= b;
  __CPROVER_assert(
    v[0] == -2 && v[1] == 2 && v[2] == 4 && v[3] == 8, "_Bool shift count");
  return 0;
}
