// Ill-formed: a namespace-scope object of an incomplete class type.
struct S;
S s;
struct S
{
  int v;
};
int main()
{
  return 0;
}
