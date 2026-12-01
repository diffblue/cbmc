struct M
{
  int a = 0;
  int &operator[](long)
  {
    return a;
  }
  int &operator[](unsigned long)
  {
    return a;
  }
};

int main()
{
  M m;
  // ambiguous: int converts to long and to unsigned long alike
  return m[1];
}
