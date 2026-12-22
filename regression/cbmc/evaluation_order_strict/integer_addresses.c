int main(void)
{
  int *p = (int *)0x1000;
  int *q = (int *)0x2000;
  // different integer addresses: different memory
  int r = (*p = 1) + (*q = 2);
  // the same integer address
  int s = (*p = 1) + (*p = 2);
  // overlapping bytes: the int at 0x1000 and the char at 0x1003
  int t = (*p = 1) + *(char *)0x1003;
  // adjacent bytes
  int u = (*p = 1) + *(char *)0x1004;
  return r + s + t + u;
}
