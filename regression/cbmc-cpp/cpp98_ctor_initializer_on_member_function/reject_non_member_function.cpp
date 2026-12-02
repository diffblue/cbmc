// A ctor-initializer belongs to a constructor only.
int x;
void g() : x(1)
{
}
int main()
{
  g();
}
