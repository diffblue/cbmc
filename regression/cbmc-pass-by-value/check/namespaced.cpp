#include "pass_by_value_stub.h"

namespace other_ns
{
struct dstringt
{
  unsigned n;
};
} // namespace other_ns

// Only the global ::dstringt is cheap; other_ns::dstringt must not match,
// even though its simple name is also "dstringt".
void f(const other_ns::dstringt &x);
void g(const ::dstringt &y);
