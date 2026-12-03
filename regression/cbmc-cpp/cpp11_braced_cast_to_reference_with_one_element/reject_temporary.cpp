// Ill-formed: an lvalue reference to a non-const type cannot bind to the
// temporary that L{1} creates.
int main()
{
  using L = int &;
  int x = L{1};
  return x;
}
