// N5008 [temp.inst]/3: instantiating box<table<key>> does not instantiate
// the definition of its member class storage, so table<key>, and with it
// hasher<key>, is not instantiated before the explicit specialization of
// hasher<key> ([temp.expl.spec]/7).  CBMC's own goto-symex/solver_hardness.h
// declares a std::vector<std::unordered_map<K, V>> member before its
// `template <> struct std::hash<K>'.
namespace lib
{
template <class T>
struct hasher
{
  static const int value = 0;
};

template <class T>
struct equal
{
  static const int value = 0;
};
} // namespace lib

template <class T>
struct box
{
  struct storage
  {
    T value;
  };
  int size = 1;
};

template <class K>
struct table
{
  static const int hash_value = lib::hasher<K>::value;
  static const int equal_value = lib::equal<K>::value;
  int code() const
  {
    static_assert(lib::hasher<K>::value == 42, "the explicit specialization");
    return lib::hasher<K>::value;
  }
};

struct key
{
  int a;
};

template <class T>
struct named_hasher
{
};

template <class T, class H = named_hasher<T>>
struct named_table
{
  H h;
  int hash(const T &t) const
  {
    return h(t);
  }
};

struct holder
{
  box<table<key>> b;
  // names named_table<key> (and so named_hasher<key>): the front end
  // instantiates the specializations
  box<named_table<key>> *p = nullptr;
};

// not declared where named_hasher<key> is instantiated: the explicit
// specialization below instantiates it again
using key_alias = key;

template <>
struct named_hasher<key_alias>
{
  int operator()(const key &k) const
  {
    return k.a + 1;
  }
};

namespace lib
{
template <>
struct hasher<key>
{
  static const int value = 42;
};
} // namespace lib

template <>
struct lib::equal<key>
{
  static const int value = 7;
};

int main()
{
  holder h;
  table<key> t;
  __CPROVER_assert(table<key>::hash_value == 42, "member of the instance");
  __CPROVER_assert(table<key>::equal_value == 7, "qualified name");
  __CPROVER_assert(t.code() == 42, "member function of the instance");
  __CPROVER_assert(h.b.size == 1, "the member");
  named_table<key> n;
  __CPROVER_assert(n.hash(key{2}) == 3, "named through an alias");
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
