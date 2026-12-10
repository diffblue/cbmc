_BitInt(4) add(_BitInt(4) a, _BitInt(4) b)
{
  return a + b;
}

_BitInt(4) shift(_BitInt(4) a)
{
  a <<= 1;
  return a;
}

int main(void)
{
  _BitInt(4) seven = 7;
  add(seven, 1);
  shift(seven);
  seven++;
  return 0;
}
