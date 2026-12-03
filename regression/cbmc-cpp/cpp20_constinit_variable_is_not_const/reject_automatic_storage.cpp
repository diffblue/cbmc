// constinit applies only to a variable with static or thread storage
// duration.
int main()
{
  constinit int g = 3;
  return g;
}
