// Ill-formed: the operand of -- cannot be a bool.
int main()
{
  bool f = true;
  --f;
  return f;
}
