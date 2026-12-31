/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/byte_operators.h>
#include <util/c_types.h>
#include <util/expr_initializer.h>
#include <util/magic.h>
#include <util/namespace.h>
#include <util/pointer_expr.h>
#include <util/simplify_expr.h>
#include <util/std_expr.h>
#include <util/threeval.h>

#include "boolbv.h"
#include "boolbv_type.h"

#include <algorithm>
#include <iterator>

/// Get the values of the indices, offsets, conditions and pointers in
/// \p object, the operand of an address-of expression. The object itself is
/// not a value: replacing an array or an element by its value would yield
/// the address of a constant rather than that of the object.
/// \param object: the operand of an address-of expression
/// \param solver: the solver to get values from
/// \return \p object with the values of its indices, offsets, conditions
///   and pointers
static exprt get_object(const exprt &object, const decision_proceduret &solver)
{
  if(object.id() == ID_index)
  {
    index_exprt result = to_index_expr(object);
    result.array() = get_object(result.array(), solver);
    result.index() = solver.get(result.index());
    return std::move(result);
  }
  else if(object.id() == ID_member)
  {
    member_exprt result = to_member_expr(object);
    result.compound() = get_object(result.compound(), solver);
    return std::move(result);
  }
  else if(
    object.id() == ID_byte_extract_little_endian ||
    object.id() == ID_byte_extract_big_endian)
  {
    byte_extract_exprt result = to_byte_extract_expr(object);
    result.op() = get_object(result.op(), solver);
    result.offset() = solver.get(result.offset());
    return std::move(result);
  }
  else if(object.id() == ID_if)
  {
    if_exprt result = to_if_expr(object);
    result.cond() = solver.get(result.cond());
    result.true_case() = get_object(result.true_case(), solver);
    result.false_case() = get_object(result.false_case(), solver);
    return std::move(result);
  }
  else if(object.id() == ID_typecast)
  {
    typecast_exprt result = to_typecast_expr(object);
    result.op() = get_object(result.op(), solver);
    return std::move(result);
  }
  else if(object.id() == ID_dereference)
  {
    dereference_exprt result = to_dereference_expr(object);
    result.pointer() = solver.get(result.pointer());
    return std::move(result);
  }

  // symbols, constants, and other objects
  return object;
}

exprt boolbvt::get(const exprt &expr) const
{
  // Do not evaluate the object of an address-of expression, only the values
  // in it.
  if(expr.id() == ID_address_of)
  {
    address_of_exprt result = to_address_of_expr(expr);
    result.object() = get_object(result.object(), *this);
    return std::move(result);
  }

  // Arrays that the array decision procedure handles have no bit-vector of
  // their own (a symbol may have an empty one). As when converting them, lower
  // byte operators first. An array whose size has no value in the model, such
  // as an array of infinite size of the string solver, is handled below: a
  // symbol that an index expression reads has the values of the procedure,
  // any other symbol is its own value, which string_refinementt::get takes as
  // an array that the model does not determine, and other expressions have
  // their operands evaluated.
  if(is_unbounded_array(expr.type()) && array_size_has_value(expr.type()))
  {
    return bv_get_unbounded_array(
      has_byte_operator(expr) ? lower_byte_operators(expr, ns) : expr);
  }

  // An element of such an array. If the model does not determine its value,
  // evaluate the operands as below.
  if(
    expr.id() == ID_index &&
    is_unbounded_array(to_index_expr(expr).array().type()) &&
    array_size_has_value(to_index_expr(expr).array().type()))
  {
    if(auto value = get_unbounded_array_element_value(to_index_expr(expr)))
      return std::move(*value);
  }

  if(expr.id()==ID_symbol ||
     expr.id()==ID_nondet_symbol)
  {
    const irep_idt &identifier=expr.get(ID_identifier);

    const auto map_entry_opt = map.get_map_entry(identifier);

    if(map_entry_opt.has_value())
    {
      const boolbv_mapt::map_entryt &map_entry = *map_entry_opt;
      // an input expression must either be untyped (this is used for obtaining
      // the value of clock symbols, which do not have a fixed type as the clock
      // type is computed during symbolic execution) or match the type stored in
      // the mapping
      if(expr.type() == map_entry.type)
        return bv_get_rec(expr, map_entry.literal_map, 0);
      else
      {
        PRECONDITION(expr.type() == typet{});
        exprt skeleton = expr;
        skeleton.type() = map_entry.type;
        return bv_get_rec(skeleton, map_entry.literal_map, 0);
      }
    }
  }

  return SUB::get(expr);
}

exprt boolbvt::get_value(const exprt &expr) const
{
  // For non-boolean expressions that were converted to SAT variables,
  // read the value directly from the SAT model.
  if(!expr.is_boolean())
  {
    auto cache_it = bv_cache.find(expr);
    if(cache_it != bv_cache.end())
      return bv_get(cache_it->second, expr.type());
  }

  // For symbols, get() already reads from the SAT model.
  if(expr.id() == ID_symbol || expr.id() == ID_nondet_symbol)
    return get(expr);

  // For booleans, read the propositional value.
  if(expr.is_boolean())
  {
    auto value = get_bool(expr);
    if(value.has_value())
      return *value ? static_cast<exprt>(true_exprt()) : false_exprt();
  }

  // Recursively evaluate operands.
  exprt tmp = expr;
  for(auto &op : tmp.operands())
  {
    exprt tmp_op = get_value(op);
    op.swap(tmp_op);
  }
  return tmp;
}

exprt boolbvt::bv_get_rec(const exprt &expr, const bvt &bv, std::size_t offset)
  const
{
  const typet &type = expr.type();

  if(type.id()==ID_bool)
  {
    PRECONDITION(bv.size() > offset);
    // clang-format off
    switch(prop.l_get(bv[offset]).get_value())
    {
    case tvt::tv_enumt::TV_FALSE: return false_exprt();
    case tvt::tv_enumt::TV_TRUE:  return true_exprt();
    case tvt::tv_enumt::TV_UNKNOWN: return false_exprt(); // default
    }
    // clang-format on
  }

  bvtypet bvtype=get_bvtype(type);

  if(bvtype==bvtypet::IS_UNKNOWN)
  {
    if(type.id()==ID_array)
    {
      const auto &array_type = to_array_type(type);

      if(is_unbounded_array(type))
        return bv_get_unbounded_array(expr);

      const typet &subtype = array_type.element_type();
      const auto &sub_width_opt = bv_width.get_width_opt(subtype);

      if(sub_width_opt.has_value() && *sub_width_opt > 0)
      {
        const std::size_t width = boolbv_width(type);

        std::size_t sub_width = *sub_width_opt;

        exprt::operandst op;
        op.reserve(width/sub_width);

        for(std::size_t new_offset=0;
            new_offset<width;
            new_offset+=sub_width)
        {
          const index_exprt index{
            expr,
            from_integer(new_offset / sub_width, array_type.index_type())};
          op.push_back(bv_get_rec(index, bv, offset + new_offset));
        }

        exprt dest=exprt(ID_array, type);
        dest.operands().swap(op);
        return dest;
      }
      else
      {
        return array_exprt{{}, array_type};
      }
    }
    else if(type.id() == ID_struct || type.id() == ID_struct_tag)
    {
      const struct_typet::componentst &components =
        type.id() == ID_struct
          ? to_struct_type(type).components()
          : ns.follow_tag(to_struct_tag_type(type)).components();
      std::size_t new_offset=0;
      exprt::operandst op;
      op.reserve(components.size());

      for(const auto &c : components)
      {
        const typet &subtype = c.type();

        const member_exprt member{expr, c.get_name(), subtype};
        op.push_back(bv_get_rec(member, bv, offset + new_offset));

        new_offset += boolbv_width(subtype);
      }

      return struct_exprt(std::move(op), type);
    }
    else if(type.id() == ID_union || type.id() == ID_union_tag)
    {
      const union_typet::componentst &components =
        type.id() == ID_union
          ? to_union_type(type).components()
          : ns.follow_tag(to_union_tag_type(type)).components();

      if(components.empty())
        return empty_union_exprt(type);

      // Any idea that's better than just returning the first component?
      std::size_t component_nr=0;

      const typet &subtype = components[component_nr].type();

      const member_exprt member{
        expr, components[component_nr].get_name(), subtype};
      return union_exprt(
        components[component_nr].get_name(),
        bv_get_rec(member, bv, offset),
        type);
    }
    else if(type.id()==ID_complex)
    {
      const std::size_t width = boolbv_width(type);

      const typet &subtype = to_complex_type(type).subtype();
      const std::size_t sub_width = boolbv_width(subtype);
      CHECK_RETURN(sub_width > 0);
      DATA_INVARIANT(
        width == sub_width * 2,
        "complex type has two elements of equal bit width");

      return complex_exprt{
        bv_get_rec(complex_real_exprt{expr}, bv, 0 * sub_width),
        bv_get_rec(complex_imag_exprt{expr}, bv, 1 * sub_width),
        to_complex_type(type)};
    }
  }

  const std::size_t width = boolbv_width(type);
  PRECONDITION(bv.size() >= offset + width);

  std::string value;
  value.reserve(width);

  for(std::size_t bit_nr=offset; bit_nr<offset+width; bit_nr++)
  {
    char ch = '0';
    // clang-format off
    switch(prop.l_get(bv[bit_nr]).get_value())
    {
    case tvt::tv_enumt::TV_FALSE: ch = '0'; break;
    case tvt::tv_enumt::TV_TRUE: ch = '1'; break;
    case tvt::tv_enumt::TV_UNKNOWN: ch = '0'; break;
    }
    // clang-format on

    value += ch;
  }

  // The above collects bits starting with the least significant bit,
  // but we need the most significant bit first.
  std::reverse(value.begin(), value.end());

  switch(bvtype)
  {
  case bvtypet::IS_UNKNOWN:
    PRECONDITION(
      type.id() == ID_string || type.id() == ID_empty ||
      type.id() == ID_enumeration);
    if(type.id()==ID_string)
    {
      mp_integer int_value=binary2integer(value, false);
      irep_idt s;
      if(int_value>=string_numbering.size())
        s=irep_idt();
      else
        s = string_numbering[numeric_cast_v<std::size_t>(int_value)];

      return constant_exprt(s, type);
    }
    else if(type.id() == ID_empty)
    {
      return constant_exprt{irep_idt(), type};
    }
    else if(type.id() == ID_enumeration)
    {
      auto &elements = to_enumeration_type(type).elements();
      mp_integer int_value = binary2integer(value, false);
      if(int_value >= elements.size())
        return nil_exprt{};
      else
        return constant_exprt{
          elements[numeric_cast_v<std::size_t>(int_value)].id(), type};
    }
    break;

  case bvtypet::IS_RANGE:
  {
    mp_integer int_value = binary2integer(value, false);
    mp_integer from = string2integer(type.get_string(ID_from));

    return constant_exprt(integer2string(int_value + from), type);
    break;
  }

  case bvtypet::IS_C_BIT_FIELD:
  case bvtypet::IS_VERILOG_UNSIGNED:
  case bvtypet::IS_VERILOG_SIGNED:
  case bvtypet::IS_C_BOOL:
  case bvtypet::IS_FIXED:
  case bvtypet::IS_FLOAT:
  case bvtypet::IS_UNSIGNED:
  case bvtypet::IS_SIGNED:
  case bvtypet::IS_BV:
  case bvtypet::IS_C_ENUM:
  {
    const irep_idt bvrep = make_bvrep(
      width, [&value](size_t i) { return value[value.size() - i - 1] == '1'; });
    return constant_exprt(bvrep, type);
  }
  }

  UNREACHABLE;
}

exprt boolbvt::bv_get(const bvt &bv, const typet &type) const
{
  nil_exprt skeleton;
  skeleton.type() = type;
  return bv_get_rec(skeleton, bv, 0);
}

exprt boolbvt::bv_get_cache(const exprt &expr) const
{
  if(expr.is_boolean())
    return get(expr);

  // look up literals in cache
  bv_cachet::const_iterator it=bv_cache.find(expr);
  CHECK_RETURN(it != bv_cache.end());

  return bv_get(it->second, expr.type());
}

std::optional<exprt> boolbvt::bv_get_unbounded_array_element(
  const index_exprt &index,
  bool with_default) const
{
  const typet &type = index.type();

  if(is_unbounded_array(type))
  {
    // An element of an array of arrays is an array of the array decision
    // procedure of its own, unless no constraint mentions it.
    if(!arrays.get_number(index).has_value())
      return {};

    return with_default ? get_array_with_default(index)
                        : bv_get_unbounded_array(index);
  }
  else if(type.id() == ID_bool)
  {
    // Boolean elements are in the literal cache rather than the bit-vector
    // cache. Do not use get(), which evaluates the operands when the element
    // is not in the formula, and would thus recurse into this array.
    const auto value = get_bool(index);
    if(!value.has_value())
      return {};

    return *value ? exprt{true_exprt{}} : exprt{false_exprt{}};
  }

  const auto cache_it = bv_cache.find(index);
  if(cache_it == bv_cache.end())
    return {};

  return bv_get(cache_it->second, type);
}

exprt boolbvt::bv_get_scalar(const exprt &expr) const
{
  if(expr.is_constant())
    return expr;

  if(expr.is_boolean())
  {
    const auto value = get_bool(expr);
    if(value.has_value())
      return *value ? exprt{true_exprt{}} : exprt{false_exprt{}};
  }
  else
  {
    const auto cache_it = bv_cache.find(expr);
    if(cache_it != bv_cache.end())
      return bv_get(cache_it->second, expr.type());
  }

  // Do not evaluate arrays: their indices may include this expression.
  if(expr.type().id() == ID_array)
    return nil_exprt{};

  if(expr.id() == ID_symbol || expr.id() == ID_nondet_symbol)
    return get(expr);

  if(!expr.has_operands())
    return nil_exprt{};

  exprt result = expr;
  for(auto &op : result.operands())
  {
    op = bv_get_scalar(op);
    if(op.is_nil())
      return nil_exprt{};
  }

  return simplify_expr(std::move(result), ns);
}

std::map<mp_integer, exprt> boolbvt::bv_get_unbounded_array_values(
  const exprt &expr,
  const std::optional<mp_integer> &size,
  bool with_default) const
{
  // search array indices, and only use those applicable to a particular model
  // (array theory may have seen other indices, which might only be live under a
  // different model)

  std::map<mp_integer, exprt> values;

  const auto opt_num = arrays.get_number(expr);
  if(!opt_num.has_value())
    return values;

  // get root
  const auto index_map_it = index_map.find(arrays.find_number(*opt_num));
  if(index_map_it == index_map.end())
    return values;

  const typet &element_type = to_array_type(expr.type()).element_type();

  for(const auto &array_index : index_map_it->second)
  {
    // Skip elements that no constraint mentions: any value will do.
    const auto value = bv_get_unbounded_array_element(
      index_exprt{expr, array_index, element_type}, with_default);
    if(!value.has_value())
      continue;

    const auto index_mpint =
      numeric_cast<mp_integer>(bv_get_scalar(array_index));

    if(
      index_mpint.has_value() && *index_mpint >= 0 &&
      (!size.has_value() || *index_mpint < *size))
    {
      if(value->is_nil())
        values[*index_mpint] = exprt(ID_unknown, element_type);
      else
        values[*index_mpint] = *value;
    }
  }

  return values;
}

exprt boolbvt::bv_get_unbounded_array(const exprt &expr) const
{
  // first, try to get size

  const typet &type = expr.type();
  const exprt &size_expr = to_array_type(type).size();
  exprt size = simplify_expr(get(size_expr), ns);

  // get the numeric value, unless it's infinity
  const auto size_opt = numeric_cast<mp_integer>(size);

  auto values = bv_get_unbounded_array_values(expr, size_opt, false);

  // An element that is an array without the value of any element is not
  // known either.
  for(auto it = values.begin(); it != values.end();)
  {
    if(it->second.id() == ID_array_list && !it->second.has_operands())
      it = values.erase(it);
    else
      ++it;
  }

  // The number of elements, including those of arrays of arrays.
  std::optional<mp_integer> number_of_elements = size_opt;
  for(const typet *element_type = &to_array_type(type).element_type();
      number_of_elements.has_value() && is_unbounded_array(*element_type);
      element_type = &to_array_type(*element_type).element_type())
  {
    const auto element_size = numeric_cast<mp_integer>(
      simplify_expr(get(to_array_type(*element_type).size()), ns));
    if(element_size.has_value() && *element_size >= 0)
      *number_of_elements *= *element_size;
    else
      number_of_elements.reset();
  }

  // Elsewhere, the definition of the array may determine the value. Do not
  // try this for each of the elements of large arrays.
  if(
    number_of_elements.has_value() && *size_opt >= 0 &&
    *number_of_elements <= MAX_FLATTENED_ARRAY_SIZE)
  {
    std::set<mp_integer> indices;
    for(mp_integer i = 0; i < *size_opt; ++i)
    {
      const auto value_it = values.find(i);
      if(value_it == values.end() || value_it->second.id() == ID_unknown)
        indices.insert(indices.end(), i);
    }

    for(auto &index_and_value :
        get_array_element_values(expr, std::move(indices)))
    {
      values[index_and_value.first] = std::move(index_and_value.second);
    }
  }

  exprt result;

  if(!size_opt.has_value() || values.size() != *size_opt)
  {
    result = array_list_exprt({}, to_array_type(type));

    result.operands().reserve(values.size()*2);

    for(auto it = values.begin(); it != values.end(); it++)
    {
      exprt index=from_integer(it->first, size.type());
      result.add_to_operands(std::move(index), exprt{it->second});
    }
  }
  else
  {
    // set the size
    result=exprt(ID_array, type);

    // allocate operands
    std::size_t size_int = numeric_cast_v<std::size_t>(*size_opt);
    result.operands().resize(size_int, exprt{ID_unknown});

    // search uninterpreted functions

    for(auto it = values.begin(); it != values.end(); it++)
    {
      result.operands()[numeric_cast_v<std::size_t>(it->first)].swap(
        it->second);
    }
  }

  return result;
}

void boolbvt::record_array_definition(const equal_exprt &equality)
{
  for(const auto &[side, other] :
      {std::pair{equality.lhs(), equality.rhs()},
       std::pair{equality.rhs(), equality.lhs()}})
  {
    if(side.id() == ID_index)
    {
      const auto &index_expr = to_index_expr(side);
      array_element_definitions.emplace(
        index_expr.array(), std::pair{index_expr.index(), other});
    }
    else
      array_definitions.emplace(side, other);
  }
}

const std::vector<std::optional<std::size_t>> &
boolbvt::array_default_sources() const
{
  if(
    array_default_sources_cache.has_value() &&
    array_default_sources_cache->solver_calls ==
      prop.get_number_of_solver_calls() &&
    array_default_sources_cache->sources.size() == arrays.size() &&
    array_default_sources_cache->equalities == array_equalities.size())
  {
    return array_default_sources_cache->sources;
  }

  // Outside the indices that the array decision procedure considers, an
  // update of an array has the values of the array it updates, an if-then-else
  // those of the case that the condition selects, and the arrays of an
  // equality that holds the same values.
  unsigned_union_find same_default;
  same_default.resize(arrays.size());

  for(std::size_t i = 0; i < arrays.size(); i++)
  {
    const exprt &array = arrays[i];
    const exprt *other = nullptr;

    if(array.id() == ID_with)
      other = &to_with_expr(array).old();
    else if(array.id() == ID_update)
      other = &to_update_expr(array).old();
    else if(array.id() == ID_if)
    {
      const auto &if_expr = to_if_expr(array);
      const auto cond = get_bool(if_expr.cond());
      other = !cond.has_value() || *cond ? &if_expr.true_case()
                                         : &if_expr.false_case();
    }

    if(other != nullptr)
    {
      const auto other_number = arrays.get_number(*other);
      if(other_number.has_value())
        same_default.make_union(i, *other_number);
    }
  }

  for(const auto &array_equality : array_equalities)
  {
    if(!prop.l_get(array_equality.l).is_true())
      continue;

    const auto number1 = arrays.get_number(array_equality.f1);
    const auto number2 = arrays.get_number(array_equality.f2);
    if(number1.has_value() && number2.has_value())
      same_default.make_union(*number1, *number2);
  }

  // An array_of expression determines the values of its set.
  std::vector<std::optional<std::size_t>> array_of_of_root(arrays.size());
  for(std::size_t i = 0; i < arrays.size(); i++)
  {
    auto &array_of = array_of_of_root[same_default.find(i)];
    if(arrays[i].id() == ID_array_of && !array_of.has_value())
      array_of = i;
  }

  std::vector<std::optional<std::size_t>> sources;
  sources.reserve(arrays.size());
  for(std::size_t i = 0; i < arrays.size(); i++)
    sources.push_back(array_of_of_root[same_default.find(i)]);

  array_default_sources_cache = array_default_sources_cachet{
    prop.get_number_of_solver_calls(),
    array_equalities.size(),
    std::move(sources)};

  return array_default_sources_cache->sources;
}

std::optional<exprt> boolbvt::get_array_default_value(
  const exprt &array,
  const exprt::operandst &indices,
  std::set<std::pair<exprt, exprt::operandst>> &visited) const
{
  // the indices that remain once the first one has been applied
  const auto rest = [&indices]()
  { return exprt::operandst(std::next(indices.begin()), indices.end()); };
  // whether the first index has the value of index
  const auto first_index_is = [this, &indices](const exprt &index)
  {
    const auto value1 = numeric_cast<mp_integer>(bv_get_scalar(index));
    const auto value2 = numeric_cast<mp_integer>(bv_get_scalar(indices[0]));
    if(!value1.has_value() || !value2.has_value())
      return std::optional<bool>{};
    return std::optional<bool>{*value1 == *value2};
  };

  if(!visited.emplace(array, indices).second)
    return {};

  if(array.id() == ID_with)
  {
    // operands are old, where, new value, where, new value, ... and the last
    // update is the outermost one
    const auto &operands = array.operands();
    for(std::size_t i = operands.size() - 1; !indices.empty() && i >= 2; i -= 2)
    {
      const auto updated = first_index_is(operands[i - 1]);
      if(!updated.has_value())
        return {};
      if(*updated)
        return get_array_default_value(operands[i], rest(), visited);
    }

    return get_array_default_value(to_with_expr(array).old(), indices, visited);
  }
  else if(array.id() == ID_if)
  {
    const auto &if_expr = to_if_expr(array);
    const exprt cond = bv_get_scalar(if_expr.cond());
    if(cond == true)
      return get_array_default_value(if_expr.true_case(), indices, visited);
    else if(cond == false)
      return get_array_default_value(if_expr.false_case(), indices, visited);
  }
  else if(array.id() == ID_array_of)
  {
    const exprt &what = to_array_of_expr(array).what();
    if(!indices.empty())
      return get_array_default_value(what, rest(), visited);
    else if(is_unbounded_array(what.type()))
      return get_array_with_default(what);

    exprt value = bv_get_scalar(what);
    if(value.is_constant())
      return value;
  }
  else if(array.id() == ID_index)
  {
    const auto &index_expr = to_index_expr(array);
    exprt::operandst array_indices{index_expr.index()};
    array_indices.insert(array_indices.end(), indices.begin(), indices.end());
    return get_array_default_value(index_expr.array(), array_indices, visited);
  }
  else if(array.id() == ID_symbol || array.id() == ID_nondet_symbol)
  {
    const auto definitions = array_definitions.equal_range(array);
    for(auto it = definitions.first; it != definitions.second; ++it)
    {
      if(auto value = get_array_default_value(it->second, indices, visited))
        return value;
    }

    if(indices.empty())
      return {};

    const auto element_definitions =
      array_element_definitions.equal_range(array);
    for(auto it = element_definitions.first; it != element_definitions.second;
        ++it)
    {
      if(first_index_is(it->second.first) == true)
      {
        if(
          auto value =
            get_array_default_value(it->second.second, rest(), visited))
        {
          return value;
        }
      }
    }
  }

  return {};
}

std::map<mp_integer, exprt> boolbvt::get_array_element_values(
  const exprt &array,
  std::set<mp_integer> indices) const
{
  std::map<mp_integer, exprt> values;

  const auto value_of = [this](const exprt &index)
  { return numeric_cast<mp_integer>(bv_get_scalar(index)); };

  // The elements at the indices in `which` have the value of expr, if the
  // model determines it.
  const auto set_values =
    [this, &values](const exprt &expr, const std::set<mp_integer> &which)
  {
    const auto value = get_value_if_determined(expr);
    if(value.has_value())
    {
      for(const auto &index : which)
        values.emplace(index, *value);
    }
  };

  // An array to follow with the elements at indices of the array
  // `array[outer_indices[0]][outer_indices[1]]...`. Following the definition
  // of the array for all indices at once avoids walking long chains of
  // updates once for each index. Only the definitions of a symbol give more
  // than one way to go.
  struct statet
  {
    exprt array;
    std::vector<mp_integer> outer_indices;
    std::set<mp_integer> indices;
  };
  std::vector<statet> worklist;
  worklist.push_back(statet{array, {}, std::move(indices)});
  // the indices that have been followed for a symbol and outer indices
  std::map<std::pair<exprt, std::vector<mp_integer>>, std::set<mp_integer>>
    visited;

  while(!worklist.empty())
  {
    statet state = std::move(worklist.back());
    worklist.pop_back();

    while(true)
    {
      for(auto it = state.indices.begin(); it != state.indices.end();)
        it = values.count(*it) != 0 ? state.indices.erase(it) : std::next(it);
      if(state.indices.empty())
        break;

      const exprt &current = state.array;

      if(current.id() == ID_with)
      {
        // operands are old, where, new value, where, new value, ... and the
        // last update is the outermost one
        const exprt::operandst &operands = current.operands();
        std::optional<std::size_t> update;
        bool unknown_where = false;
        for(std::size_t i = operands.size() - 1; i >= 2; i -= 2)
        {
          const auto where = value_of(operands[i - 1]);
          if(!where.has_value())
          {
            unknown_where = true;
            break;
          }
          else if(!state.outer_indices.empty())
          {
            if(*where == state.outer_indices.front())
            {
              update = i;
              break;
            }
          }
          else if(state.indices.erase(*where) != 0)
            set_values(operands[i], {*where});
        }

        if(unknown_where)
          break;
        else if(update.has_value())
        {
          state.outer_indices.erase(state.outer_indices.begin());
          state.array = exprt{operands[*update]};
        }
        else
          state.array = exprt{to_with_expr(current).old()};
      }
      else if(current.id() == ID_if)
      {
        const exprt cond = bv_get_scalar(to_if_expr(current).cond());
        if(cond == true)
          state.array = exprt{to_if_expr(current).true_case()};
        else if(cond == false)
          state.array = exprt{to_if_expr(current).false_case()};
        else
          break;
      }
      else if(current.id() == ID_array_of)
      {
        if(state.outer_indices.empty())
        {
          set_values(to_array_of_expr(current).what(), state.indices);
          break;
        }

        state.outer_indices.erase(state.outer_indices.begin());
        state.array = exprt{to_array_of_expr(current).what()};
      }
      else if(current.id() == ID_array)
      {
        const exprt::operandst &operands = current.operands();
        const auto in_range = [&operands](const mp_integer &index)
        {
          const auto i = numeric_castt<std::size_t>{}(index);
          return i.has_value() && *i < operands.size()
                   ? i
                   : std::optional<std::size_t>{};
        };

        if(state.outer_indices.empty())
        {
          for(const auto &index : state.indices)
          {
            if(const auto i = in_range(index))
              set_values(operands[*i], {index});
          }
          break;
        }

        const auto i = in_range(state.outer_indices.front());
        if(!i.has_value())
          break;

        state.outer_indices.erase(state.outer_indices.begin());
        state.array = exprt{operands[*i]};
      }
      else if(current.id() == ID_index)
      {
        const auto index = value_of(to_index_expr(current).index());
        if(!index.has_value())
          break;

        state.outer_indices.insert(state.outer_indices.begin(), *index);
        state.array = exprt{to_index_expr(current).array()};
      }
      else if(current.id() == ID_symbol || current.id() == ID_nondet_symbol)
      {
        // Continue with the arrays that the symbol is asserted to equal, and
        // the arrays that its elements are asserted to equal.
        std::set<mp_integer> &followed =
          visited[{current, state.outer_indices}];
        std::set<mp_integer> new_indices;
        std::set_difference(
          state.indices.begin(),
          state.indices.end(),
          followed.begin(),
          followed.end(),
          std::inserter(new_indices, new_indices.end()));
        followed.insert(new_indices.begin(), new_indices.end());

        if(new_indices.empty())
          break;

        const auto definitions = array_definitions.equal_range(current);
        for(auto it = definitions.first; it != definitions.second; ++it)
        {
          worklist.push_back(
            statet{it->second, state.outer_indices, new_indices});
        }

        const auto element_definitions =
          array_element_definitions.equal_range(current);
        for(auto it = element_definitions.first;
            it != element_definitions.second;
            ++it)
        {
          const auto index = value_of(it->second.first);
          if(!index.has_value())
            continue;
          else if(state.outer_indices.empty())
          {
            if(new_indices.count(*index) != 0)
              set_values(it->second.second, {*index});
          }
          else if(*index == state.outer_indices.front())
          {
            worklist.push_back(statet{
              it->second.second,
              {std::next(state.outer_indices.begin()),
               state.outer_indices.end()},
              new_indices});
          }
        }

        break;
      }
      else
        break;
    }
  }

  return values;
}

std::optional<exprt>
boolbvt::get_unbounded_array_element_value(const index_exprt &index) const
{
  PRECONDITION(is_unbounded_array(index.array().type()));
  PRECONDITION(!is_unbounded_array(index.type()));

  const auto value = bv_get_unbounded_array_element(index, false);
  if(value.has_value() && value->is_not_nil())
    return value;

  const auto index_value =
    numeric_cast<mp_integer>(bv_get_scalar(index.index()));
  if(!index_value.has_value())
    return {};

  const auto values = bv_get_unbounded_array_values(
    index.array(), std::optional<mp_integer>{}, false);
  const auto value_it = values.find(*index_value);
  if(value_it != values.end() && value_it->second.id() != ID_unknown)
    return value_it->second;

  auto element_values = get_array_element_values(index.array(), {*index_value});
  if(element_values.empty())
    return {};

  return std::move(element_values.begin()->second);
}

bool boolbvt::array_size_has_value(const typet &type) const
{
  return numeric_cast<mp_integer>(
           simplify_expr(get(to_array_type(type).size()), ns))
    .has_value();
}

std::optional<exprt> boolbvt::get_value_if_determined(const exprt &expr) const
{
  if(is_unbounded_array(expr.type()))
  {
    // get() may return the expression itself (see there).
    exprt value = get(expr);
    if(
      value.id() == ID_array ||
      (value.id() == ID_array_list && value.has_operands()))
    {
      return value;
    }
    return {};
  }

  if(expr.is_constant())
    return expr;

  if(expr.is_boolean())
  {
    const auto value = get_bool(expr);
    if(value.has_value())
      return *value ? exprt{true_exprt{}} : exprt{false_exprt{}};
  }
  else
  {
    const auto cache_it = bv_cache.find(expr);
    if(cache_it != bv_cache.end())
      return bv_get(cache_it->second, expr.type());
  }

  if(expr.id() == ID_symbol || expr.id() == ID_nondet_symbol)
  {
    if(map.get_map_entry(expr.get(ID_identifier)).has_value())
      return get(expr);
  }
  else if(
    expr.id() == ID_index &&
    is_unbounded_array(to_index_expr(expr).array().type()))
  {
    return get_unbounded_array_element_value(to_index_expr(expr));
  }
  else if(expr.has_operands() && expr.id() != ID_address_of)
  {
    // Evaluate the operands (but not that of an address-of expression, which
    // is not a value), e.g., of typecasts that lowering byte operators yields.
    exprt result = expr;
    for(auto &op : result.operands())
    {
      auto value = get_value_if_determined(op);
      if(!value.has_value())
        return {};
      op = std::move(*value);
    }

    if(
      expr.id() == ID_array || expr.id() == ID_struct ||
      expr.id() == ID_union || expr.id() == ID_vector ||
      expr.id() == ID_complex)
    {
      return result;
    }

    simplify(result, ns);
    if(result.is_constant())
      return result;
  }

  return {};
}

exprt boolbvt::get_array_with_default(const exprt &expr) const
{
  PRECONDITION(is_unbounded_array(expr.type()));
  const array_typet &array_type = to_array_type(expr.type());

  // Follow the definition of the array, else use the default value of the
  // arrays that it equals in the model.
  std::set<std::pair<exprt, exprt::operandst>> visited;
  auto default_value = get_array_default_value(expr, {}, visited);
  if(!default_value.has_value())
  {
    const auto number = arrays.get_number(expr);
    const auto source = number.has_value() ? array_default_sources()[*number]
                                           : std::optional<std::size_t>{};
    if(source.has_value())
    {
      visited.clear();
      default_value = get_array_default_value(arrays[*source], {}, visited);
    }
  }
  if(!default_value.has_value())
  {
    // Any value will do.
    default_value =
      zero_initializer(array_type.element_type(), source_locationt{}, ns);
    if(!default_value.has_value())
      return bv_get_unbounded_array(expr);
  }

  const exprt size = simplify_expr(get(array_type.size()), ns);
  const auto values =
    bv_get_unbounded_array_values(expr, numeric_cast<mp_integer>(size), true);

  exprt result = array_of_exprt{*default_value, array_type};
  for(const auto &index_and_value : values)
  {
    result = with_exprt{
      std::move(result),
      from_integer(index_and_value.first, size.type()),
      index_and_value.second};
  }

  return result;
}

mp_integer boolbvt::get_value(
  const bvt &bv,
  std::size_t offset,
  std::size_t width)
{
  PRECONDITION(offset + width <= bv.size());

  mp_integer value=0;
  mp_integer weight=1;

  for(std::size_t bit_nr=offset; bit_nr<offset+width; bit_nr++)
  {
    switch(prop.l_get(bv[bit_nr]).get_value())
    {
     case tvt::tv_enumt::TV_FALSE:   break;
     case tvt::tv_enumt::TV_TRUE:    value+=weight; break;
     case tvt::tv_enumt::TV_UNKNOWN: break;
     default:
       UNREACHABLE;
    }

    weight*=2;
  }

  return value;
}
