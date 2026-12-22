#include "pass_by_value_stub.h"

template <class T>
struct H
{
  unsigned operator()(const T &t) const;
};

template struct H<irep_idt>;

template <>
struct H<dstringt *>
{
  unsigned operator()(const irep_idt &explicit_spec) const;
};
