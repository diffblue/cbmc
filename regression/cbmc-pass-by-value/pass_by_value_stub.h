// A stand-in for util/dstring.h, which the fixtures include so that they can
// be checked without a compile_commands.json.
#ifndef PASS_BY_VALUE_STUB_H
#define PASS_BY_VALUE_STUB_H

struct dstringt
{
  unsigned no;
};

typedef dstringt irep_idt;

#endif
