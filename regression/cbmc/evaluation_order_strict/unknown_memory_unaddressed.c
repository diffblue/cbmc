int g;
int z;
// the address of z is taken, so a pointer may point to it
int *pz = &z;

int *ext(void);

int main(void)
{
  int q = 0;
  int *p = ext();
  // q and g are variables whose address is never taken: no pointer, whatever
  // its value, can point to them
  int r = (*p = 1) + q;
  int s = (*p = 2) + g;
  // z may be the target of p
  int t = (*p = 3) + z;
  return r + s + t;
}
