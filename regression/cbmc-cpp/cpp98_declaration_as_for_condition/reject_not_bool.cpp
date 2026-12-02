// The variable declared in the condition is contextually converted to bool.
struct S
{
  int v;
};
int main()
{
  for(int i = 0; S s = S{i}; ++i)
    break;
}
