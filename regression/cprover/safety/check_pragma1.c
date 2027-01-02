int main()
{
  int x, y;

#pragma CPROVER check push
#pragma CPROVER check disable "signed-overflow"
  int a = x * 31 + y; // not checked
#pragma CPROVER check pop

  int b = x * 31; // checked unless --no-signed-overflow-check is given

#pragma CPROVER check push
#pragma CPROVER check enable "signed-overflow"
  int c = x * 7; // checked
#pragma CPROVER check pop

  return 0;
}
