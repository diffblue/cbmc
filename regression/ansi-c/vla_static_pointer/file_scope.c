extern int n;
int B[100];

// C11 6.7.6.2p2: variably modified type at file scope
int (*p)[n] = &B;

int main(void)
{
  return 0;
}
