// Ill-formed since C++17: the operand of ++ cannot be a bool.
int main()
{
  bool f = false;
  f++;
  return f;
}
