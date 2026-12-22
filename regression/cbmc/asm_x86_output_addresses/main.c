// The address of the output arr[idx] depends on the output idx. GCC at -O0
// computes it after writing idx (arr[1] = 9), GCC at -O2 and Clang compute it
// before (arr[0] = 9), so both behaviours must be possible.
int main(void)
{
  int idx = 0, arr[2] = {0, 0};
  asm("movl $1, %0; movl $9, %1" : "=&r"(idx), "=r"(arr[idx]));
  __CPROVER_assert(
    !(idx == 1 && arr[0] == 9 && arr[1] == 0),
    "address before writing idx"); // fails
  __CPROVER_assert(
    !(idx == 1 && arr[0] == 0 && arr[1] == 9),
    "address after writing idx"); // fails
  return 0;
}
