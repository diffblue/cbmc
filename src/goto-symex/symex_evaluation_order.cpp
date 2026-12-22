/*******************************************************************\

Module: Symex footprint log for --evaluation-order-strict-symex

Author: Iason Marmanis

\*******************************************************************/

/// \file
/// Symex footprint log for --evaluation-order-strict-symex

#include "symex_evaluation_order.h"

#include <util/arith_tools.h>
#include <util/c_types.h>
#include <util/config.h>
#include <util/cprover_prefix.h>
#include <util/expr_util.h>
#include <util/fresh_symbol.h>
#include <util/pointer_expr.h>
#include <util/pointer_offset_size.h>
#include <util/pointer_predicates.h>
#include <util/simplify_expr.h>
#include <util/ssa_expr.h>
#include <util/std_code.h>
#include <util/std_expr.h>
#include <util/string_constant.h>

#include <pointer-analysis/add_failed_symbols.h>

#include "goto_symex_state.h"

#include <algorithm>

using eventt = symex_evaluation_order_statet::eventt;
using evaluation_eventst = symex_evaluation_order_statet::evaluation_eventst;
using regiont = symex_evaluation_order_statet::regiont;

/// The key of the log under which a region records the accesses that cannot
/// be attributed to an object. It is not the identifier of any object.
static const irep_idt &unknown_memory()
{
  static const irep_idt key = "evaluation_order::unknown memory";
  return key;
}

/// The key of the log under which a region records the accesses through
/// integer addresses, at the integer as offset. It is not the identifier of
/// any object.
static const irep_idt &integer_addresses()
{
  static const irep_idt key = "evaluation_order::integer addresses";
  return key;
}

/// The integer that \p pointer (renamed and simplified) is, if it is a
/// constant: the null pointer or a cast of an integer constant.
static std::optional<mp_integer> constant_address(const exprt &pointer)
{
  if(pointer.is_constant())
  {
    const constant_exprt &constant = to_constant_expr(pointer);
    if(constant.is_null_pointer())
      return mp_integer{0};
    return bvrep2integer(
      constant.get_value(), to_pointer_type(pointer.type()).get_width(), false);
  }
  else if(
    pointer.id() == ID_typecast &&
    can_cast_type<bitvector_typet>(to_typecast_expr(pointer).op().type()))
  {
    return numeric_cast<mp_integer>(to_typecast_expr(pointer).op());
  }
  return {};
}

/// The ghost variable in \p variable (see
/// symex_evaluation_order_statet::witness_variable), introduced the first
/// time as shadow_memoryt::add_field introduces its variables.
static symbol_exprt ghost_variable(
  goto_symex_statet &state,
  exprt &variable,
  const typet &type,
  const std::string &basename,
  const namespacet &ns)
{
  if(variable.is_nil())
  {
    variable = get_fresh_aux_symbol(
                 type,
                 id2string(state.source.function_id),
                 CPROVER_PREFIX + basename,
                 state.source.pc->source_location(),
                 ns.lookup(state.source.function_id).mode,
                 state.symbol_table)
                 .symbol_expr();
  }
  return to_symbol_expr(variable);
}

bool symex_evaluation_ordert::is_marker(const irep_idt &function_identifier)
{
  return function_identifier == CPROVER_PREFIX EVALUATION_ORDER_BEGIN ||
         function_identifier == CPROVER_PREFIX EVALUATION_ORDER_NODE ||
         function_identifier == CPROVER_PREFIX EVALUATION_ORDER_END;
}

void symex_evaluation_ordert::symex_marker(
  goto_symex_statet &state,
  const irep_idt &function_identifier,
  const exprt::operandst &arguments)
{
  auto &regions = state.evaluation_order.regions;

  if(function_identifier == CPROVER_PREFIX EVALUATION_ORDER_BEGIN)
    regions.emplace_back();
  else if(function_identifier == CPROVER_PREFIX EVALUATION_ORDER_END)
  {
    // the log of the region is discarded: evaluations of other full
    // expressions are ordered with those of this one
    if(!regions.empty())
      regions.pop_back();
  }
  else
  {
    PRECONDITION(function_identifier == CPROVER_PREFIX EVALUATION_ORDER_NODE);
    DATA_INVARIANT(
      arguments.size() == 5,
      CPROVER_PREFIX EVALUATION_ORDER_NODE " requires 5 arguments");
    if(regions.empty())
      return;

    const auto mask = [&arguments](std::size_t i)
    {
      DATA_INVARIANT(
        arguments[i].is_constant(),
        "the arguments of " CPROVER_PREFIX EVALUATION_ORDER_NODE
        " are constants");
      return numeric_cast_v<std::uint64_t>(to_constant_expr(arguments[i]));
    };
    regiont &region = regions.back();
    region.read_evaluation = mask(0);
    region.read_ordered = mask(1);
    region.write_evaluation = mask(2);
    region.write_ordered = mask(3);
    region.unordered = mask(4);
  }
}

/// The condition under which the bytes of \p event and \p size bytes at the
/// offset of \p target (zero: the whole object) have a byte in common.
static exprt overlap(
  const eventt &event,
  const exprt &offset,
  const std::optional<mp_integer> &constant_offset,
  const mp_integer &size)
{
  if(event.size == 0 || size == 0)
    return true_exprt{};

  if(event.constant_offset.has_value() && constant_offset.has_value())
  {
    return make_boolean_expr(
      *event.constant_offset < *constant_offset + size &&
      *constant_offset < *event.constant_offset + event.size);
  }

  if(event.offset == offset)
    return true_exprt{};

  const typet &type = offset.type();
  return and_exprt{
    binary_relation_exprt{
      event.offset, ID_lt, plus_exprt{offset, from_integer(size, type)}},
    binary_relation_exprt{
      offset, ID_lt, plus_exprt{event.offset, from_integer(event.size, type)}}};
}

/// Returns true if \p event is an access to \p size bytes at the offset of
/// \p target, under the same condition on the pointer.
static bool same_bytes(
  const eventt &event,
  const exprt &condition,
  const exprt &offset,
  const std::optional<mp_integer> &constant_offset,
  const mp_integer &size)
{
  if(event.size != size || event.condition != condition)
    return false;
  if(size == 0)
    return true;
  if(event.constant_offset.has_value() || constant_offset.has_value())
    return event.constant_offset == constant_offset;
  return event.offset == offset;
}

/// The condition that \p size bytes at \p offset include the byte at
/// \p byte.
static exprt
accesses_byte(const exprt &offset, const mp_integer &size, const exprt &byte)
{
  return and_exprt{
    binary_relation_exprt{offset, ID_le, byte},
    binary_relation_exprt{
      byte, ID_lt, plus_exprt{offset, from_integer(size, offset.type())}}};
}

/// Calls \p f for the events of \p entry that may have a byte in common
/// with \p size bytes at \p constant_offset (all events, if the offset is
/// not constant or \p size is zero, which stands for the whole object),
/// until \p f returns true. The events at offsets that are not constant are
/// included only if \p with_symbolic is true and \p constant_offset is not
/// a constant offset of a known number of bytes.
template <typename entryt, typename functiont>
static void for_each_candidate(
  entryt &entry,
  const std::optional<mp_integer> &constant_offset,
  const mp_integer &size,
  bool with_symbolic,
  functiont f)
{
  for(auto &event : entry.others)
  {
    if(f(event))
      return;
  }

  if(with_symbolic && (size == 0 || !constant_offset.has_value()))
  {
    for(auto &event : entry.at_symbolic_offset)
    {
      if(f(event))
        return;
    }
  }

  auto it = entry.at_constant_offset.begin();
  auto end = entry.at_constant_offset.end();
  if(size != 0 && constant_offset.has_value())
  {
    // events that start before the last byte, and that are long enough to
    // reach the first one
    it = entry.at_constant_offset.upper_bound(
      *constant_offset - entry.largest_size);
    end = entry.at_constant_offset.lower_bound(*constant_offset + size);
  }
  for(; it != end; ++it)
  {
    if(f(it->second))
      return;
  }
}

/// Compare an access by the current evaluation of \p region with the
/// accesses that the region has logged for the same object and for unknown
/// memory, and log it. An access to unknown memory, which may be to any
/// object, is compared with all logged accesses.
/// \param region The region
/// \param object The L1 identifier of the accessed object, or
///   \ref unknown_memory
/// \param condition The condition under which the access is to \p object
/// \param offset The offset of the first byte accessed
/// \param constant_offset The value of \p offset, if constant
/// \param size The number of bytes accessed, or zero for the whole object
/// \param is_write Whether the access is a write
/// \param may_be_pointed_to Whether a pointer may point to \p object
/// \param guard The guard of the state in which the access happens
/// \param witness Returns the witness of \p object in \p region (see
///   regiont::witness), introducing it if there is none yet
/// \param [out] footprint The entry whose
///   evaluation_eventst::at_symbolic_offset_footprint the caller must extend
///   by the access (an access of a known number of bytes at an offset that
///   is not constant), or null
/// \return The condition under which the access conflicts with a logged
///   access, given \p guard and \p condition
static exprt check_and_log(
  regiont &region,
  const irep_idt &object,
  const exprt &condition,
  const exprt &offset,
  const std::optional<mp_integer> &constant_offset,
  const mp_integer &size,
  bool is_write,
  bool may_be_pointed_to,
  const guardt &guard,
  const std::function<exprt()> &witness,
  evaluation_eventst *&footprint)
{
  footprint = nullptr;
  const std::uint64_t evaluation =
    is_write ? region.write_evaluation : region.read_evaluation;
  // not attributed to an evaluation of this region
  if(evaluation == 0)
    return false_exprt{};
  const bool at_symbolic_offset = size != 0 && !constant_offset.has_value();
  const std::uint64_t ordered =
    is_write ? region.write_ordered : region.read_ordered;

  auto &log = region.log[object];
  if(may_be_pointed_to)
    region.pointed_to.insert(object);

  // Earlier accesses of the current evaluation to the same bytes. The
  // evaluations of a region execute one after the other, so no other
  // evaluation has accessed the object since: an earlier access of the same
  // kind whose guard the current guard implies has the same conflicts, and
  // one that is a write implies this one for all later accesses.
  evaluation_eventst *own = nullptr;
  eventt *same_kind = nullptr;
  bool repeated = false, implied = false;
  for(auto &entry : log)
  {
    if(entry.evaluation != evaluation || (!entry.is_write && is_write))
      continue;
    if(entry.is_write == is_write)
      own = &entry;
    for_each_candidate(
      entry,
      constant_offset,
      size,
      true,
      [&](eventt &event)
      {
        if(!same_bytes(event, condition, offset, constant_offset, size))
          return false;
        guardt remaining = event.guard;
        remaining -= guard;
        if(entry.is_write != is_write)
          implied = implied || remaining.is_true();
        else
        {
          same_kind = &event;
          repeated = remaining.is_true();
        }
        return repeated;
      });
    if(repeated)
      return same_kind->conflict;
  }

  // a read conflicts with unordered writes, a write with all unordered
  // accesses
  exprt::operandst conflicts;
  const auto compare = [&](const std::vector<evaluation_eventst> &entries)
  {
    for(const auto &entry : entries)
    {
      if((entry.evaluation & ~ordered) == 0 || (!entry.is_write && !is_write))
        continue;

      for_each_candidate(
        entry,
        constant_offset,
        size,
        false,
        [&](const eventt &event)
        {
          const exprt overlapping =
            overlap(event, offset, constant_offset, size);
          if(!overlapping.is_false())
          {
            // the part of the guard of the event that the current guard
            // does not imply
            guardt remaining = event.guard;
            remaining -= guard;
            conflicts.push_back(
              conjunction({remaining.as_expr(), event.condition, overlapping}));
          }
          return false;
        });

      // The accesses at offsets that are not constant: one of them has a
      // byte in common with this access iff, for some value of the witness,
      // both access the byte at the witness. The witness is
      // nondeterministic and is not constrained anywhere else, and the
      // pass asserts that there is no conflict (see
      // goto-instrument/evaluation_order_strict.h), so the solver may
      // choose the witness, for each property, in the common bytes. As for
      // the witness byte of the pass, an assumption of the result (as with
      // --cover, which turns assertions into assumptions) does not exclude
      // a conflict.
      if(entry.at_symbolic_offset_footprint.is_not_nil())
      {
        if(size == 0)
          conflicts.push_back(entry.at_symbolic_offset_footprint);
        else
        {
          conflicts.push_back(and_exprt{
            entry.at_symbolic_offset_footprint,
            accesses_byte(offset, size, witness())});
        }
      }
    }
  };
  // Unknown memory may be any object that a pointer may point to (accesses
  // to unknown memory are accesses to the whole object, so they overlap
  // every event). A variable whose address the program never takes is not
  // such an object: in C, a pointer to an object is obtained by taking its
  // address (or that of an element or member, also for the conversion of
  // an array to a pointer) and by arithmetic within the object, and the
  // pass checks the whole program, initial values included, for that.
  if(object == unknown_memory())
  {
    for(const auto &object_log : region.log)
    {
      if(region.pointed_to.count(object_log.first) != 0)
        compare(object_log.second);
    }
  }
  else
  {
    compare(log);
    const auto unknown = region.log.find(unknown_memory());
    if(unknown != region.log.end() && region.pointed_to.count(object) != 0)
      compare(unknown->second);
  }
  exprt conflict = disjunction(conflicts);

  if(implied)
    return conflict;

  if(same_kind != nullptr)
  {
    // the same access under another guard: keep one event for both
    if(same_kind->conflict != conflict)
    {
      same_kind->conflict =
        if_exprt{same_kind->guard.as_expr(), same_kind->conflict, conflict};
    }
    same_kind->guard |= guard;
    // the event is the only one of its evaluation and kind (own)
    if(at_symbolic_offset)
      footprint = own;
    return conflict;
  }

  if(own == nullptr)
  {
    log.push_back({evaluation, is_write, {}, 0, {}, {}, nil_exprt{}});
    own = &log.back();
  }
  eventt event{offset, constant_offset, size, guard, condition, conflict};
  if(size != 0 && constant_offset.has_value())
  {
    own->largest_size = std::max(own->largest_size, size);
    own->at_constant_offset.emplace(*constant_offset, std::move(event));
  }
  else if(at_symbolic_offset)
  {
    own->at_symbolic_offset.push_back(std::move(event));
    footprint = own;
  }
  else
    own->others.push_back(std::move(event));
  return conflict;
}

std::vector<symex_evaluation_ordert::targett> symex_evaluation_ordert::resolve(
  goto_symex_statet &state,
  const exprt &address,
  exprt &unattributed) const
{
  // Prepare the pointer as goto_symext::dereference_rec does: propagate the
  // constants that symex knows, so that a known address yields its object
  // only, and ask the value set (which uses L1 names) for the rest.
  exprt pointer = state.rename<L1_WITH_CONSTANT_PROPAGATION>(address, ns).get();
  simplify(pointer, ns);
  pointer = state.field_sensitivity.apply(ns, state, std::move(pointer), false);

  const std::vector<exprt> value_set =
    state.value_set.get_value_set(pointer, ns);

  // The values that are objects; whether the pointer may be null or an
  // integer address, which CBMC's pointer encoding represents as offsets in
  // object 0 (offset 0 is null); and whether it may be something else, which
  // a dereference turns into a failed object: unknown and invalid pointers,
  // and the objects that stand for such failures.
  std::vector<const object_descriptor_exprt *> objects;
  bool may_be_null = false, may_be_integer = false;
  bool may_fail = value_set.empty();
  for(const exprt &value : value_set)
  {
    if(value.id() != ID_object_descriptor)
    {
      may_fail = true;
      continue;
    }
    const object_descriptor_exprt &o = to_object_descriptor_expr(value);
    const exprt &root_object = o.root_object();
    if(root_object.id() == ID_null_object)
    {
      // the null pointer, or an integer address that pointer arithmetic
      // computed from it
      may_be_null = true;
      may_be_integer = may_be_integer || !o.offset().is_zero();
    }
    else if(root_object.id() == ID_integer_address)
    {
      // the integer may be zero
      may_be_null = true;
      may_be_integer = true;
    }
    else if(
      root_object.id() == ID_string_constant ||
      (root_object.id() == ID_symbol && !is_failed_symbol(root_object) &&
       !root_object.get_bool(ID_C_invalid_object)))
    {
      objects.push_back(&o);
    }
    else
      may_fail = true;
  }

  const typet offset_type = signed_size_type();
  // the offset of the pointer in its object, as for a dereference
  const auto offset_of_pointer = [&]()
  {
    exprt offset = simplify_expr(
      state
        .rename(
          typecast_exprt::conditional_cast(
            pointer_offset(pointer), offset_type),
          ns)
        .get(),
      ns);
    std::optional<mp_integer> constant_offset;
    if(offset.is_constant())
      constant_offset = numeric_cast_v<mp_integer>(to_constant_expr(offset));
    return std::pair{std::move(offset), std::move(constant_offset)};
  };

  std::vector<targett> targets;
  exprt::operandst conditions;
  for(const object_descriptor_exprt *o : objects)
  {
    targett target;

    const exprt &root_object = o->root_object();
    mp_integer base_offset = 0;
    if(root_object.id() == ID_string_constant)
    {
      target.object = "string_constant::" +
                      id2string(to_string_constant(root_object).value());
    }
    else if(is_ssa_expr(root_object))
    {
      target.object = to_ssa_expr(root_object).get_l1_object_identifier();
      // a field of an object that symex has split into its fields
      if(const auto field_offset = compute_pointer_offset(root_object, ns))
        base_offset = field_offset->get();
    }
    else
      target.object = to_symbol_expr(root_object).get_identifier();

    // the condition that value_set_dereferencet::build_reference_to uses
    if(objects.size() == 1 && !may_fail && !may_be_null)
      target.condition = true_exprt{};
    else
    {
      const address_of_exprt object_pointer{o->object()};
      exprt condition =
        o->offset() == 0
          ? exprt{equal_exprt{
              typecast_exprt::conditional_cast(pointer, object_pointer.type()),
              object_pointer}}
          : same_object(pointer, object_pointer);
      target.condition =
        simplify_expr(state.rename(std::move(condition), ns).get(), ns);
      if(target.condition.is_false())
        continue;
    }

    // the offset in the root object, as for a dereference
    if(o->offset().is_constant())
    {
      target.constant_offset =
        numeric_cast_v<mp_integer>(to_constant_expr(o->offset())) + base_offset;
      target.offset = from_integer(*target.constant_offset, offset_type);
    }
    else
      std::tie(target.offset, target.constant_offset) = offset_of_pointer();

    conditions.push_back(target.condition);
    targets.push_back(std::move(target));
  }

  // Integer addresses. CBMC's pointer encoding makes an integer the bits of
  // a pointer (bv_pointerst): object number in the top bits, offset in the
  // others. So an integer i below 2^(width - object bits) is the address of
  // offset i in object 0, the object of the null pointer, which no object
  // of the program is; a dereference turns it into __CPROVER_memory[i].
  // Two accesses through such addresses thus access a common byte iff their
  // byte ranges at these offsets overlap, which is what the log compares,
  // and they never access an object of the program. The condition is
  // integer_address(pointer) (object 0 and not null); for the other values
  // of the pointer (an integer whose top bits are not zero, or a pointer
  // converted to an integer and back in a way the value set lost) the
  // access is attributed to unknown memory below.
  if(may_be_integer)
  {
    targett target;
    target.object = integer_addresses();
    const std::optional<mp_integer> constant = constant_address(pointer);
    const std::size_t pointer_width =
      to_bitvector_type(pointer.type()).get_width();
    if(
      constant.has_value() && *constant > 0 &&
      *constant < power(2, pointer_width - config.bv_encoding.object_bits))
    {
      target.condition = true_exprt{};
      target.constant_offset = *constant;
      target.offset = from_integer(*constant, offset_type);
    }
    else
    {
      target.condition =
        simplify_expr(state.rename(integer_address(pointer), ns).get(), ns);
      std::tie(target.offset, target.constant_offset) = offset_of_pointer();
    }
    if(!target.condition.is_true())
      may_fail = true;
    if(!target.condition.is_false())
    {
      conditions.push_back(target.condition);
      targets.push_back(std::move(target));
    }
  }

  // What remains: the pointer is not null, and not one of the targets.
  // Where it is null, the access is to no memory and is neither compared
  // nor logged. This loses no conflict that matters: an execution with a
  // null dereference has undefined behaviour in every order (C11 6.5.3.2p4),
  // so the orders cannot differ in a defined result, and --pointer-check
  // (on by default) reports the dereference itself. The value set of symex
  // is per path and sound, so a pointer whose value set holds only the null
  // object at offset 0 is null.
  if(!may_fail)
    unattributed = false_exprt{};
  else
  {
    conditions.push_back(simplify_expr(
      state
        .rename(
          equal_exprt{
            pointer, null_pointer_exprt{to_pointer_type(pointer.type())}},
          ns)
        .get(),
      ns));
    unattributed = simplify_expr(not_exprt{disjunction(conditions)}, ns);
  }

  return targets;
}

void symex_evaluation_ordert::symex_access(
  goto_symex_statet &state,
  const exprt &lhs,
  const exprt::operandst &arguments)
{
  DATA_INVARIANT(
    arguments.size() == 4,
    CPROVER_PREFIX EVALUATION_ORDER_ACCESS " requires 4 arguments");
  if(lhs.is_nil())
    return;

  auto &regions = state.evaluation_order.regions;

  // an access of unknown kind is a write, one of unknown size is to the
  // whole object
  const bool is_write = !simplify_expr(arguments[2], ns).is_false();
  mp_integer size = 0;
  if(
    const auto constant_size =
      numeric_cast<mp_integer>(simplify_expr(arguments[1], ns)))
  {
    if(*constant_size > 0)
      size = *constant_size;
  }

  // the common case: not within an evaluation
  if(std::none_of(
       regions.begin(),
       regions.end(),
       [is_write](const regiont &region) {
         return (is_write ? region.write_evaluation : region.read_evaluation) !=
                0;
       }))
  {
    symex_assign(state, lhs, true_exprt{});
    return;
  }

  const bool may_be_pointed_to = !simplify_expr(arguments[3], ns).is_false();
  exprt unattributed;
  const std::vector<targett> targets =
    resolve(state, arguments[0], unattributed);

  exprt::operandst no_conflict;
  for(const targett &target : targets)
  {
    // an access to the whole object has no offset
    const exprt offset = size == 0 ? exprt{nil_exprt{}} : target.offset;
    const std::optional<mp_integer> constant_offset =
      size == 0 ? std::optional<mp_integer>{} : target.constant_offset;

    exprt::operandst conflicts;
    for(regiont &region : regions)
    {
      const auto witness = [&]()
      {
        auto entry = region.witness.find(target.object);
        if(entry == region.witness.end())
        {
          const symbol_exprt symbol = ghost_variable(
            state,
            state.evaluation_order.witness_variable,
            signed_size_type(),
            "evaluation_order_witness",
            ns);
          symex_assign(
            state,
            symbol,
            side_effect_expr_nondett{
              symbol.type(), state.source.pc->source_location()});
          entry = region.witness
                    .emplace(target.object, state.rename(symbol, ns).get())
                    .first;
        }
        return entry->second;
      };
      evaluation_eventst *footprint;
      conflicts.push_back(check_and_log(
        region,
        target.object,
        target.condition,
        offset,
        constant_offset,
        size,
        is_write,
        may_be_pointed_to,
        state.guard,
        witness,
        footprint));
      if(footprint != nullptr)
      {
        // Extend the footprint by the access, under the guard and the
        // condition, as the events record them. Each value of the footprint
        // is a new L2 instance of a ghost variable, so that the comparisons
        // with it stay small.
        exprt accessed = conjunction(
          {state.guard.as_expr(),
           target.condition,
           accesses_byte(offset, size, witness())});
        if(footprint->at_symbolic_offset_footprint.is_not_nil())
        {
          accessed =
            or_exprt{footprint->at_symbolic_offset_footprint, accessed};
        }
        const symbol_exprt symbol = ghost_variable(
          state,
          state.evaluation_order.footprint_variable,
          bool_typet{},
          "evaluation_order_footprint",
          ns);
        symex_assign(state, symbol, accessed);
        footprint->at_symbolic_offset_footprint =
          state.rename(symbol, ns).get();
      }
    }
    no_conflict.push_back(
      or_exprt{not_exprt{target.condition}, not_exprt{disjunction(conflicts)}});
  }
  // An access that cannot be attributed to an object (for the values of the
  // pointer that are not null and not one of the targets) is an access to
  // unknown memory: it conflicts with the accesses to any object that a
  // pointer may point to, and to unknown memory, by the evaluations
  // unordered with it. Whether the pointer is valid is the business of
  // --pointer-check.
  if(!unattributed.is_false())
  {
    exprt::operandst conflicts;
    for(regiont &region : regions)
    {
      // an access to the whole object needs no witness
      evaluation_eventst *footprint;
      conflicts.push_back(check_and_log(
        region,
        unknown_memory(),
        unattributed,
        nil_exprt{},
        {},
        0,
        is_write,
        true,
        state.guard,
        []() -> exprt { UNREACHABLE; },
        footprint));
      INVARIANT(
        footprint == nullptr,
        "an access to the whole object has no footprint at offsets");
    }
    no_conflict.push_back(
      or_exprt{not_exprt{unattributed}, not_exprt{disjunction(conflicts)}});
  }

  symex_assign(
    state,
    lhs,
    typecast_exprt::conditional_cast(
      simplify_expr(conjunction(no_conflict), ns), lhs.type()));
}

void symex_evaluation_ordert::symex_pending(
  goto_symex_statet &state,
  const exprt &lhs)
{
  if(lhs.is_nil())
    return;

  const auto &regions = state.evaluation_order.regions;
  const bool pending = std::any_of(
    regions.begin(),
    regions.end(),
    [](const regiont &region) { return region.unordered != 0; });
  symex_assign(
    state,
    lhs,
    typecast_exprt::conditional_cast(make_boolean_expr(pending), lhs.type()));
}
