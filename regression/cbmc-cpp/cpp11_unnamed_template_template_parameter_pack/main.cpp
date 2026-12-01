template <typename...>
struct type_list
{
};

// an unnamed template template parameter pack
template <template <typename...> class...>
struct template_list
{
};

template <template <typename...> class... Cs>
constexpr int count(template_list<Cs...>)
{
  return sizeof...(Cs);
}

template <typename... Ts>
struct tuple_like
{
};

int main()
{
  __CPROVER_assert(count(template_list<>{}) == 0, "empty");
  __CPROVER_assert(
    count(template_list<type_list, tuple_like, type_list>{}) == 3, "three");
  __CPROVER_assert(false, "WRONG (must FAIL)");
  return 0;
}
