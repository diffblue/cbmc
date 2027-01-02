/*******************************************************************\

Module:

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include "ssa_expr.h"

#include "pointer_expr.h"

/// The suffix that \p expr, a member or an element at a constant index of
/// an expression, adds to that expression's identifiers: "..component_name"
/// or "[[index]]".
static std::string access_suffix(const exprt &expr)
{
  if(expr.id() == ID_member)
    return ".." + id2string(to_member_expr(expr).get_component_name());

  PRECONDITION(expr.id() == ID_index);
  return "[[" +
         id2string(to_constant_expr(to_index_expr(expr).index()).get_value()) +
         "]]";
}

/// If \p expr is:
/// - a symbol_exprt "s" add "s" to \p id
///   - a member_exprt, apply recursively and add "..component_name"
///   - an index_exprt where the index is a constant, apply recursively on the
///     array and add "[[index]]"
static void initialize_ssa_identifier(std::string &id, const exprt &expr)
{
  if(auto member = expr_try_dynamic_cast<member_exprt>(expr))
  {
    initialize_ssa_identifier(id, member->struct_op());
    id += access_suffix(expr);
  }
  else if(auto index = expr_try_dynamic_cast<index_exprt>(expr))
  {
    initialize_ssa_identifier(id, index->array());
    id += access_suffix(expr);
  }
  else if(auto symbol = expr_try_dynamic_cast<symbol_exprt>(expr))
    id += id2string(symbol->identifier());
  else
    UNREACHABLE;
}

ssa_exprt::ssa_exprt(const exprt &expr) : symbol_exprt(expr.type())
{
  set(ID_C_SSA_symbol, true);
  add(ID_expression, expr);
  with_source_location(expr.source_location());
  std::string id;
  initialize_ssa_identifier(id, expr);
  identifier(id);
  set(ID_L1_object_identifier, id);
}

/// If \p expr is a symbol "s" add to \p id "s!l0@l1#l2" and to
/// \p l1_object_id "s!l0@l1".
/// If \p expr is a member or index expression, recursively apply the procedure
/// and add "..component_name" or "[[index]]" to both.
static void build_ssa_identifier_rec(
  const exprt &expr,
  const irep_idt &l0,
  const irep_idt &l1,
  const irep_idt &l2,
  std::string &id,
  std::string &l1_object_id)
{
  if(expr.id() == ID_member)
  {
    const member_exprt &member = to_member_expr(expr);

    build_ssa_identifier_rec(member.struct_op(), l0, l1, l2, id, l1_object_id);

    const std::string suffix = access_suffix(expr);
    id += suffix;
    l1_object_id += suffix;
  }
  else if(expr.id() == ID_index)
  {
    const index_exprt &index = to_index_expr(expr);

    build_ssa_identifier_rec(index.array(), l0, l1, l2, id, l1_object_id);

    const std::string suffix = access_suffix(expr);
    id += suffix;
    l1_object_id += suffix;
  }
  else if(expr.id() == ID_symbol)
  {
    const std::string &symid = id2string(to_symbol_expr(expr).identifier());
    id += symid;
    l1_object_id += symid;

    if(!l0.empty())
    {
      // Distinguish different threads of execution
      id += '!';
      id += id2string(l0);
      l1_object_id += '!';
      l1_object_id += id2string(l0);
    }

    if(!l1.empty())
    {
      // Distinguish different calls to the same function (~stack frame)
      id += '@';
      id += id2string(l1);
      l1_object_id += '@';
      l1_object_id += id2string(l1);
    }

    if(!l2.empty())
    {
      // Distinguish SSA steps for the same variable
      id += '#';
      id += id2string(l2);
    }
  }
  else
    UNREACHABLE;
}

static std::pair<irep_idt, irep_idt> build_identifier(
  const exprt &expr,
  const irep_idt &l0,
  const irep_idt &l1,
  const irep_idt &l2)
{
  std::string id;
  std::string l1_object_id;

  build_ssa_identifier_rec(expr, l0, l1, l2, id, l1_object_id);

  return std::make_pair(irep_idt(id), irep_idt(l1_object_id));
}

static void update_identifier(ssa_exprt &ssa)
{
  const irep_idt &l0 = ssa.get_level_0();
  const irep_idt &l1 = ssa.get_level_1();
  const irep_idt &l2 = ssa.get_level_2();

  auto idpair = build_identifier(ssa.get_original_expr(), l0, l1, l2);
  ssa.identifier(idpair.first);
  ssa.set(ID_L1_object_identifier, idpair.second);
}

void ssa_exprt::set_expression(exprt expr)
{
  // A member, or an element at a constant index, of the current expression
  // (as field sensitivity makes for each field of an object): its
  // identifiers are the current ones with the access appended, which saves
  // building them from scratch
  const exprt &current = get_original_expr();
  std::string suffix;
  if(
    (expr.id() == ID_member && to_member_expr(expr).compound() == current) ||
    (expr.id() == ID_index && to_index_expr(expr).array() == current &&
     to_index_expr(expr).index().is_constant()))
  {
    suffix = access_suffix(expr);
  }

  type() = as_const(expr).type();
  add(ID_expression, std::move(expr));

  if(suffix.empty())
  {
    ::update_identifier(*this);
    return;
  }

  identifier(id2string(identifier()) + suffix);
  set(
    ID_L1_object_identifier, id2string(get(ID_L1_object_identifier)) + suffix);
}

irep_idt ssa_exprt::get_object_name() const
{
  const exprt &original_expr = get_original_expr();

  if(original_expr.id() == ID_symbol)
    return to_symbol_expr(original_expr).identifier();

  return to_symbol_expr(object_descriptor_exprt::root_object(original_expr))
    .identifier();
}

const ssa_exprt ssa_exprt::get_l1_object() const
{
  object_descriptor_exprt ode(get_original_expr());

  ssa_exprt root(ode.root_object());
  if(!get_level_0().empty())
    root.set(ID_L0, get(ID_L0));
  if(!get_level_1().empty())
    root.set(ID_L1, get(ID_L1));
  ::update_identifier(root);

  return root;
}

const irep_idt ssa_exprt::get_l1_object_identifier() const
{
#if 0
  return get_l1_object().get_identifier();
#else
  // the above is the clean version, this is the fast one, using
  // an identifier cached during build_identifier
  return get(ID_L1_object_identifier);
#endif
}

void ssa_exprt::set_level_0(std::size_t i)
{
  set(ID_L0, i);
  ::update_identifier(*this);
}

void ssa_exprt::set_level_1(std::size_t i)
{
  set(ID_L1, i);
  ::update_identifier(*this);
}

void ssa_exprt::set_level_2(std::size_t i)
{
  set(ID_L2, i);

  // Only the L2 index changes: the identifier is the L1 object identifier
  // (which stays as it is) with "#<L2>" after the root object's part, that is,
  // after the root symbol's identifier and the L0 and L1 indices, rather than
  // built from scratch
  const std::string &l1_object_id = id2string(get(ID_L1_object_identifier));
  std::size_t root_length = id2string(get_object_name()).size();
  const irep_idt &l0 = get_level_0();
  if(!l0.empty())
    root_length += 1 + id2string(l0).size();
  const irep_idt &l1 = get_level_1();
  if(!l1.empty())
    root_length += 1 + id2string(l1).size();
  INVARIANT(
    root_length <= l1_object_id.size(),
    "the L1 object identifier starts with the root object's part");

  const std::string &l2 = id2string(get_level_2());
  std::string id;
  id.reserve(l1_object_id.size() + 1 + l2.size());
  id.append(l1_object_id, 0, root_length);
  id += '#';
  id += l2;
  id.append(l1_object_id, root_length, std::string::npos);
  identifier(id);
}

void ssa_exprt::remove_level_2()
{
  remove(ID_L2);
  identifier(get_l1_object_identifier());
}

/* Used to determine whether or not an identifier can be built
   * before trying and getting an exception */
bool ssa_exprt::can_build_identifier(const exprt &expr)
{
  if(expr.id() == ID_symbol)
    return true;
  else if(expr.id() == ID_member)
    return can_build_identifier(to_member_expr(expr).compound());
  else if(expr.id() == ID_index)
    return can_build_identifier(to_index_expr(expr).array());
  else
    return false;
}

ssa_exprt remove_level_2(ssa_exprt ssa)
{
  ssa.remove_level_2();
  return ssa;
}
