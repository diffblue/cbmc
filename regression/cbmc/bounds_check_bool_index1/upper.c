int main()
{
  __CPROVER_bool arr[3];
  int i;
  __CPROVER_assume(i == 3);
  __CPROVER_bool x = arr[i];
}
