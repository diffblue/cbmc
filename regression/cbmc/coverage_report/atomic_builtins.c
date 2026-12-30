int main()
{
  int x = 0, expected = 1;
  int old = __atomic_fetch_add(&x, 1, __ATOMIC_SEQ_CST);
  int now = __sync_add_and_fetch(&x, 2);
  int prev = __sync_val_compare_and_swap(&x, 3, 4);
  int lock = __sync_lock_test_and_set(&x, 5);
  __sync_lock_release(&x);
  _Bool swapped = __atomic_compare_exchange_n(
    &x, &expected, 6, 0, __ATOMIC_SEQ_CST, __ATOMIC_SEQ_CST);
  __CPROVER_assert(
    old == 0 && now == 3 && prev == 3 && lock == 4 && !swapped && expected == 0,
    "atomic operations");
  return 0;
}
