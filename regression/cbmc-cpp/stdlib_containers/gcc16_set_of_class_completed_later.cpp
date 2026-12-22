// std::set<late> named while `late' is only declared, against libstdc++ 16.
// gcc 16's <set> reaches the node type through `_Node_traits<_Val, _Val
// *>::_Node' (a typedef of _Rb_tree_node<_Val>) and __rb_tree::_Node's union
// storage, so the node layout and _Rb_tree<late>'s `_S_key(const _Node &)'
// depend on late being complete when they are used; the node's value must
// lie inside the node when late::operator< reads it.
#include <set>
extern "C" void __CPROVER_assert(bool, const char *);
class late; // complete only after the container instance is named
std::set<late> make_set();
inline std::set<late> wrap()
{
  std::set<late> s;
  return s;
}
class late
{
public:
  int v;
  bool operator<(const late &o) const
  {
    return v < o.v;
  }
};
std::set<late> make_set()
{
  std::set<late> s;
  s.insert(late{3});
  s.insert(late{1});
  return s;
}
int main()
{
  std::set<late> s = make_set();
  __CPROVER_assert(s.size() == 2 && s.begin()->v == 1, "set of a late class");
  return 0;
}
