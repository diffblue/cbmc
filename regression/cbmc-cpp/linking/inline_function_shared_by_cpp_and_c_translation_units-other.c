#include "inline_function_shared_by_cpp_and_c_translation_units-shared.h"
int c_side(struct stream *s)
{
  return stream_position(s) + 1;
}
