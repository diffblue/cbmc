int main(void)
{
  int i = 0;
  // undefined: the store is not sequenced after the side effect of i++
  i = i++;
  return i;
}
