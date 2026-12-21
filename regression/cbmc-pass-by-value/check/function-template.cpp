#include "pass_by_value_stub.h"

template <class T>
void tf(const T &t);

void use()
{
  tf(irep_idt{});
}

void g(const irep_idt &id);
