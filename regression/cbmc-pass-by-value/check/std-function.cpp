#include "pass_by_value_stub.h"

#include <functional>

void cb(std::function<void(const irep_idt &k)> callback);
