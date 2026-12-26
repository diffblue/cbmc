// The address of the output arr[idx] depends on the output idx. GCC at -O0
// computes it after writing idx (arr[1] = 9), GCC at -O2 and Clang compute it
// before (arr[0] = 9), so both behaviours must be possible.
int main(void)
{
  // all instructions modeled (none)
  int idx = 0, arr[2] = {0, 0};
  asm("" : "=r"(idx), "=r"(arr[idx]) : "0"(1), "1"(9));
  __CPROVER_assert(
    !(idx == 1 && arr[0] == 9 && arr[1] == 0),
    "address before writing idx"); // fails
  __CPROVER_assert(
    !(idx == 1 && arr[0] == 0 && arr[1] == 9),
    "address after writing idx"); // fails

  // an instruction that is not modeled
  int j = 0, brr[2] = {0, 0};
  asm("unknown_instruction" : "=r"(j), "=r"(brr[j]));
  __CPROVER_assert(brr[1] == 0, "address after writing j");  // fails
  __CPROVER_assert(brr[0] == 0, "address before writing j"); // fails

  return 0;
}
