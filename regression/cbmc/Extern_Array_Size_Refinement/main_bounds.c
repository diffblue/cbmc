// The bounds check on an access made before the size became known must use
// the refined size: page[9] is out of bounds for an eight-element array.
extern unsigned char page[];

unsigned char at_nine(void)
{
  return page[9];
}

unsigned char page[8];

int main(void)
{
  at_nine();
  return 0;
}
