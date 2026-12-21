#include "pass_by_value_stub.h"

template <class K>
struct M
{
  void m(const K &k);
  void non_dependent(const irep_idt &id);
};

template struct M<irep_idt>;
