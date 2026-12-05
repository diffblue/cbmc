typedef int v4si __attribute__((vector_size(16)));

int main(void)
{
  v4si v = {-4, 4, 8, 16};
  // GCC rejects a shift count of type _Bool, which Clang promotes to int
  v4si r = v >> (_Bool)1;
  __CPROVER_assert(
    r[0] == -2 && r[1] == 2 && r[2] == 4 && r[3] == 8, "_Bool shift count");
  return 0;
}
