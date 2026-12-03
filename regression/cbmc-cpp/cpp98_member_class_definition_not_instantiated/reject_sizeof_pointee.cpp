// sizeof(*p) requires the complete type incomplete_use<int>, whose
// instantiation is ill-formed.
template <class T>
struct incomplete_use
{
  typename T::type y;
};

int main()
{
  incomplete_use<int> *p = nullptr;
  __CPROVER_assert(sizeof(*p) > 0, "ill-formed");
  return 0;
}
