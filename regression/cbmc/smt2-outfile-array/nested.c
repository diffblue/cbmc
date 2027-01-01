struct S
{
  int data[2][2];
  int x;
} s;

int main()
{
  int arr[2][2];
  arr[0][0] = s.data[0][0];
  arr[1][1] = s.data[1][1];
  __CPROVER_assert(arr[1][1] == s.data[1][1], "copied");
  __CPROVER_assert(arr[0][0] == arr[1][1], "nondet");
  return 0;
}
