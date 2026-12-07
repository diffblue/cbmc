/*******************************************************************\

Module: Endianness map of the bit-level encoding of types

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// Endianness map of the bit-level encoding of types

#include "bv_endianness_map.h"

#include "boolbv_width.h"

void bv_endianness_mapt::build_little_endian(const typet &src)
{
  const auto &width_opt = boolbv_width.get_width_opt(src);
  if(!width_opt.has_value())
    return;

  const std::size_t new_size = map.size() + *width_opt;
  map.reserve(new_size);

  for(std::size_t i = map.size(); i < new_size; ++i)
    map.push_back(i);
}

void bv_endianness_mapt::build_big_endian(const typet &src)
{
  if(src.id() == ID_pointer)
    build_little_endian(src);
  else
    endianness_mapt::build_big_endian(src);
}
