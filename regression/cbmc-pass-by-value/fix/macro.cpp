#include "pass_by_value_stub.h"

#define ID(x) x

void g(ID(const irep_idt &) z);
