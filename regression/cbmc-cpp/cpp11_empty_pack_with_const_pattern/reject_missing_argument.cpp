// The leading parameter `const T &' needs an argument; only the trailing
// pack may be empty.
template <class T, class... Ts>
int combine(const T &arg, const Ts &...args)
{
  return (int)arg + (int)sizeof...(args);
}
int main()
{
  return combine();
}
