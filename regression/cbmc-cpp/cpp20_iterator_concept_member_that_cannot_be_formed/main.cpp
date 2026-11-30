// N5008 [temp.inst]/3: instantiating iter<int> instantiates the
// declarations of its members, and `const concept_of<T>' cannot be formed
// for T = int: the program is ill-formed (g++ 13: "'int' is not a class,
// struct, or union type").
template <class T>
using concept_of = typename T::concept_tag;

template <class T>
struct iter
{
  using iterator_concept = const concept_of<T>;
  int value = 1;
  int operator*() const
  {
    return value;
  }
};

int main()
{
  iter<int> i;
  return *i;
}
