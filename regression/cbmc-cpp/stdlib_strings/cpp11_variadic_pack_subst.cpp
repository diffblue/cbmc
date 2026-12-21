// Variadic template pack expansion where the pack element is a nested
// template type: invariant_violated_structured<invariant_failedt> deduces
// Params = const std::string & (std::basic_string<char, char_traits<char>,
// allocator<char>>) and forwards the pack to invariant_failedt's
// constructor.  The functions mirror CBMC's own src/util/invariant.h.

#include <string>
#include <type_traits>

struct invariant_failedt
{
  invariant_failedt(
    const std::string &file,
    const std::string &function,
    const int line,
    const std::string &backtrace,
    const std::string &condition,
    const std::string &reason)
  {
  }
};

template <class ET, typename... Params>
typename std::enable_if<std::is_base_of<invariant_failedt, ET>::value>::type
invariant_violated_structured(
  const std::string &file,
  const std::string &function,
  const int line,
  const std::string &condition,
  Params &&...params)
{
  ET to_throw(
    file, function, line, "bt", condition, std::forward<Params>(params)...);
}

inline void invariant_violated_string(
  const std::string &file,
  const std::string &function,
  const int line,
  const std::string &condition,
  const std::string &reason)
{
  invariant_violated_structured<invariant_failedt>(
    file, function, line, condition, reason);
}

int main()
{
  invariant_violated_string("file", "function", 1, "cond", "reason");
  return 0;
}
