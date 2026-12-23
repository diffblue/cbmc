int x, y;
// the addresses of x and y are taken, so a pointer may point to them
int *addresses[] = {&x, &y};

int *ext(void);

int main(void)
{
  // a pointer returned by a function without a body: symex cannot attribute
  // the writes to an object
  int *p = ext();
  // the write of *p comes after the unordered read of x
  int r = (*p = 1) + x;
  // the write of y comes after the unordered write of *p
  int s = (*p = 2) + (y = 1);
  return r + s;
}
