/*******************************************************************\

Module: Unit tests for the write summaries of the DFCC loop assigns
        inference

Author: Michael Tautschnig

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/byte_operators.h>
#include <util/c_types.h>
#include <util/cprover_prefix.h>
#include <util/namespace.h>
#include <util/pointer_expr.h>
#include <util/std_code.h>

#include <goto-instrument/contracts/dynamic-frames/dfcc_write_summaries.h>
#include <testing-utils/get_goto_model_from_c.h>
#include <testing-utils/use_catch.h>

#include <algorithm>
#include <functional>
#include <optional>

/// The summary of \p function in \p goto_model.
static dfcc_write_summaryt
summary_of(const goto_modelt &goto_model, const irep_idt &function)
{
  const namespacet ns{goto_model.symbol_table};
  dfcc_write_summariest summaries{goto_model.goto_functions, ns};
  summaries.compute({function});
  return summaries[function];
}

/// The summary of \p function in the program \p code.
static dfcc_write_summaryt
summary_of(const std::string &code, const irep_idt &function)
{
  return summary_of(get_goto_model_from_c(code), function);
}

TEST_CASE(
  "Write summaries record writes to globals and through parameters",
  "[core][goto-instrument][dfcc_write_summaries]")
{
  SECTION("Write through a parameter")
  {
    const auto summary = summary_of(
      "void f(int *p, int *q) { *p = *q; }\n"
      "void main() {}\n",
      "f");
    REQUIRE(summary.parameters == std::set<std::size_t>{0});
    REQUIRE(summary.globals.empty());
    REQUIRE_FALSE(summary.unknown);
  }

  SECTION("Write to a global")
  {
    const auto summary = summary_of(
      "int g;\n"
      "void f(void) { int l; l = 1; g = l; }\n"
      "void main() {}\n",
      "f");
    REQUIRE(summary.globals == std::set<irep_idt>{"g"});
    REQUIRE(summary.parameters.empty());
    REQUIRE_FALSE(summary.unknown);
  }

  SECTION("Write through a local that points to a parameter's object")
  {
    const auto summary = summary_of(
      "void f(int *p, int *q) { int *l = q; *l = 1; }\n"
      "void main() {}\n",
      "f");
    REQUIRE(summary.parameters == std::set<std::size_t>{1});
    REQUIRE_FALSE(summary.unknown);
  }

  SECTION("Writes of callees, through the arguments they are given")
  {
    const auto summary = summary_of(
      "int g;\n"
      "void h(int *a) { *a = 1; g = 2; }\n"
      "void f(int *p, int *q) { int l; h(&l); h(q); }\n"
      "void main() {}\n",
      "f");
    REQUIRE(summary.parameters == std::set<std::size_t>{1});
    REQUIRE(summary.globals == std::set<irep_idt>{"g"});
    REQUIRE_FALSE(summary.unknown);
  }

  SECTION("Writes through the result of a callee")
  {
    const auto summary = summary_of(
      "int *h(int *a) { return a; }\n"
      "void f(int *p) { int *q = h(p); *q = 1; }\n"
      "void main() {}\n",
      "f");
    REQUIRE(summary.parameters == std::set<std::size_t>{0});
    REQUIRE_FALSE(summary.unknown);
  }

  SECTION("Write through a cast parameter")
  {
    const auto summary = summary_of(
      "void f(void *v) { *(int *)v = 1; }\n"
      "void main() {}\n",
      "f");
    REQUIRE(summary.parameters == std::set<std::size_t>{0});
    REQUIRE_FALSE(summary.unknown);
  }

  SECTION("Write to a conditional lvalue")
  {
    // C has no conditional lvalues, so build `(c ? g1 : g2) = 1` by hand.
    goto_modelt goto_model = get_goto_model_from_c(
      "int g1;\n"
      "int g2;\n"
      "void f(int c) {}\n"
      "void main() {}\n");
    const namespacet ns{goto_model.symbol_table};
    const symbol_exprt c = ns.lookup("f::c").symbol_expr();
    const if_exprt lhs{
      notequal_exprt{c, from_integer(0, c.type())},
      ns.lookup("g1").symbol_expr(),
      ns.lookup("g2").symbol_expr()};
    goto_programt &body = goto_model.goto_functions.function_map.at("f").body;
    body.insert_before(
      std::prev(body.instructions.end()),
      goto_programt::make_assignment(lhs, from_integer(1, lhs.type())));
    const auto summary = summary_of(goto_model, "f");
    REQUIRE(summary.globals == std::set<irep_idt>{"g1", "g2"});
    REQUIRE_FALSE(summary.unknown);
  }

  SECTION("Recursion iterates to a fixpoint")
  {
    const auto summary = summary_of(
      "void f(int *p, int *q, int n)\n"
      "{ if(n) f(q, p, n - 1); else *p = 1; }\n"
      "void main() {}\n",
      "f");
    REQUIRE(summary.parameters == std::set<std::size_t>{0, 1});
    REQUIRE_FALSE(summary.unknown);
  }

  SECTION("Array operations and havoc_object write through their pointer")
  {
    const auto summary = summary_of(
      "void f(int *a, int *b, int *c)\n"
      "{\n"
      "  " CPROVER_PREFIX
      "array_set(a, 0);\n"
      "  " CPROVER_PREFIX
      "havoc_object(b);\n"
      "  int t = *c;\n"
      "}\n"
      "void main() {}\n",
      "f");
    REQUIRE(summary.parameters == std::set<std::size_t>{0, 1});
    REQUIRE_FALSE(summary.unknown);
  }
}

/// The summary of `f` in \p code after adding an OTHER instruction with
/// \p statement and \p operands to the end of its body.
static dfcc_write_summaryt summary_with_other(
  const std::string &code,
  const irep_idt &statement,
  const std::function<exprt::operandst(const namespacet &)> &operands)
{
  goto_modelt goto_model = get_goto_model_from_c(code);
  const namespacet ns{goto_model.symbol_table};
  goto_programt &body = goto_model.goto_functions.function_map.at("f").body;
  codet other{statement};
  other.operands() = operands(ns);
  body.insert_before(
    std::prev(body.instructions.end()), goto_programt::make_other(other));
  return summary_of(goto_model, "f");
}

/// The component name of \p part, a member of a dereferenced parameter, or of
/// a global, if \p dereference.
static irep_idt member_of(const exprt &part, bool dereference)
{
  REQUIRE(part.id() == ID_member);
  const exprt &compound = to_member_expr(part).compound();
  REQUIRE(compound.id() == (dereference ? ID_dereference : ID_symbol));
  return to_member_expr(part).get_component_name();
}

TEST_CASE(
  "Write summaries record the members that are written",
  "[core][goto-instrument][dfcc_write_summaries]")
{
  const std::string types =
    "struct inner { int x; int y; };\n"
    "struct S { int a; int b; struct inner in; int arr[2]; };\n"
    "struct S g;\n";

  SECTION("A member of a global")
  {
    const auto summary = summary_of(
      types +
        "void f(void) { g.a = 1; g.in.x = 2; }\n"
        "void main() {}\n",
      "f");
    REQUIRE(summary.globals.empty());
    REQUIRE(summary.global_parts.size() == 2);
    std::set<irep_idt> members;
    for(const auto &part : summary.global_parts)
      members.insert(member_of(part, false));
    // A part of a member counts as the whole member.
    REQUIRE(members == std::set<irep_idt>{"a", "in"});
  }

  SECTION("A member of what a parameter points to")
  {
    const auto summary = summary_of(
      types +
        "void f(struct S *p, int i) { p->a = 1; p->arr[i] = 2; }\n"
        "void main() {}\n",
      "f");
    REQUIRE(summary.parameters.empty());
    REQUIRE(summary.parameter_parts.size() == 1);
    std::set<irep_idt> members;
    for(const auto &part : summary.parameter_parts.at(0))
      members.insert(member_of(part, true));
    REQUIRE(members == std::set<irep_idt>{"a", "arr"});
    REQUIRE_FALSE(summary.unknown);
  }

  SECTION("A member written by a callee")
  {
    const auto summary = summary_of(
      types +
        "void h(struct inner *q) { q->x = 1; }\n"
        "void f(struct S *p) { h(&p->in); h(&g.in); }\n"
        "void main() {}\n",
      "f");
    REQUIRE(summary.parameters.empty());
    REQUIRE(summary.parameter_parts.size() == 1);
    REQUIRE(summary.parameter_parts.at(0).size() == 1);
    REQUIRE(member_of(*summary.parameter_parts.at(0).begin(), true) == "in");
    REQUIRE(summary.global_parts.size() == 1);
    REQUIRE(member_of(*summary.global_parts.begin(), false) == "in");
  }

  SECTION("A parameter that the function changes")
  {
    const auto summary = summary_of(
      types +
        "void f(struct S *p) { p = p + 1; p->a = 1; }\n"
        "void main() {}\n",
      "f");
    REQUIRE(summary.parameters == std::set<std::size_t>{0});
    REQUIRE(summary.parameter_parts.empty());
  }

  SECTION("A parameter whose address is taken")
  {
    const auto summary = summary_of(
      types +
        "void h(struct S **pp) { *pp = &g; }\n"
        "void f(struct S *p) { h(&p); p->a = 1; }\n"
        "void main() {}\n",
      "f");
    REQUIRE(summary.parameter_parts.empty());
    REQUIRE(summary.unknown);
  }
}

TEST_CASE(
  "Write summaries of OTHER instructions",
  "[core][goto-instrument][dfcc_write_summaries]")
{
  const std::string code =
    "_Bool g;\n"
    "void f(int *a, int *b) {}\n"
    "void main() {}\n";

  SECTION("array_equal writes its third operand")
  {
    const auto summary = summary_with_other(
      code,
      ID_array_equal,
      [](const namespacet &ns)
      {
        return exprt::operandst{
          ns.lookup("f::a").symbol_expr(),
          ns.lookup("f::b").symbol_expr(),
          ns.lookup("g").symbol_expr()};
      });
    REQUIRE(summary.globals == std::set<irep_idt>{"g"});
    REQUIRE(summary.parameters.empty());
    REQUIRE_FALSE(summary.unknown);
  }

  SECTION("A statement that writes nothing")
  {
    const auto summary = summary_with_other(
      code,
      ID_printf,
      [](const namespacet &ns)
      { return exprt::operandst{ns.lookup("f::a").symbol_expr()}; });
    REQUIRE(summary.globals.empty());
    REQUIRE(summary.parameters.empty());
    REQUIRE_FALSE(summary.unknown);
  }

  SECTION("A statement the analysis does not know")
  {
    const auto summary = summary_with_other(
      code,
      ID_cpp_delete,
      [](const namespacet &ns)
      { return exprt::operandst{ns.lookup("f::a").symbol_expr()}; });
    REQUIRE(summary.unknown);
  }
}

TEST_CASE(
  "Write summaries record what the result may point to",
  "[core][goto-instrument][dfcc_write_summaries]")
{
  SECTION("A parameter or a global")
  {
    const auto summary = summary_of(
      "int g;\n"
      "int *f(int *p, int n) { return n ? p : &g; }\n"
      "void main() {}\n",
      "f");
    REQUIRE(summary.result.parameters == std::set<std::size_t>{0});
    REQUIRE(summary.result.globals == std::set<irep_idt>{"g"});
    REQUIRE_FALSE(summary.result.unknown);
    REQUIRE(summary.parameters.empty());
  }

  SECTION("A pointer loaded from memory")
  {
    const auto summary = summary_of(
      "int *f(int **pp) { return *pp; }\n"
      "void main() {}\n",
      "f");
    REQUIRE(summary.result.unknown);
  }
}

TEST_CASE(
  "Write summaries are unknown where the analysis cannot name the target",
  "[core][goto-instrument][dfcc_write_summaries]")
{
  SECTION("Write through a pointer loaded from memory")
  {
    const auto summary = summary_of(
      "void f(int **pp) { **pp = 1; }\n"
      "void main() {}\n",
      "f");
    REQUIRE(summary.unknown);
  }

  SECTION("Write through a pointer made from an integer")
  {
    const auto summary = summary_of(
      "void f(unsigned long a) { *(int *)a = 1; }\n"
      "void main() {}\n",
      "f");
    REQUIRE(summary.unknown);
  }

  SECTION("Pointer stored through a member of a union")
  {
    const auto summary = summary_of(
      "void f(int *q)\n"
      "{\n"
      "  union { int *p; unsigned long l; } u;\n"
      "  u.l = (unsigned long)q;\n"
      "  *u.p = 2;\n"
      "}\n"
      "void main() {}\n",
      "f");
    REQUIRE(summary.unknown);
  }

  SECTION("Pointer in a union literal")
  {
    const auto summary = summary_of(
      "union U { int *p; unsigned long l; };\n"
      "void f(int *q)\n"
      "{\n"
      "  union U u = {.l = (unsigned long)q};\n"
      "  *u.p = 2;\n"
      "}\n"
      "void main() {}\n",
      "f");
    REQUIRE(summary.unknown);
  }

  SECTION("Pointer stored as an integer through a cast pointer")
  {
    const auto summary = summary_of(
      "void f(int *q)\n"
      "{\n"
      "  int *p;\n"
      "  *(unsigned long *)&p = (unsigned long)q;\n"
      "  *p = 2;\n"
      "}\n"
      "void main() {}\n",
      "f");
    REQUIRE(summary.unknown);
  }

  SECTION("Pointer loaded from an integer through a cast pointer")
  {
    const auto summary = summary_of(
      "void f(int *q)\n"
      "{\n"
      "  unsigned long l = (unsigned long)q;\n"
      "  **(int **)&l = 2;\n"
      "}\n"
      "void main() {}\n",
      "f");
    REQUIRE(summary.unknown);
  }

  SECTION("Call through a function pointer")
  {
    const auto summary = summary_of(
      "void f(void (*fp)(void)) { fp(); }\n"
      "void main() {}\n",
      "f");
    REQUIRE(summary.unknown);
  }

  SECTION("Call to a function without a body")
  {
    const auto summary = summary_of(
      "void h(int *);\n"
      "void f(void) { int l; h(&l); }\n"
      "void main() {}\n",
      "f");
    REQUIRE(summary.unknown);
  }

  SECTION("Built-ins without a body only write their result")
  {
    const auto summary = summary_of(
      "int nondet_int(void);\n"
      "void f(void) { int l = nondet_int(); }\n"
      "void main() {}\n",
      "f");
    REQUIRE_FALSE(summary.unknown);
    REQUIRE(summary.globals.empty());
  }
}

/// Whether \p program assigns to an expression for which \p predicate holds.
static bool assigns(
  const goto_programt &program,
  const std::function<bool(const exprt &)> &predicate)
{
  for(const auto &instruction : program.instructions)
  {
    if(instruction.is_assign() && predicate(instruction.assign_lhs()))
      return true;
  }
  return false;
}

/// Whether \p expr is the symbol \p identifier.
static bool is_symbol(const exprt &expr, const irep_idt &identifier)
{
  return expr.id() == ID_symbol &&
         to_symbol_expr(expr).identifier() == identifier;
}

/// The body that `dfcc_write_summary_bodiest` gives \p function in the
/// program \p code, for inlining into `main`, or nothing if \p function keeps
/// its body.
static std::optional<goto_programt>
summary_body_of(const std::string &code, const irep_idt &function)
{
  goto_modelt goto_model = get_goto_model_from_c(code);
  const namespacet ns{goto_model.symbol_table};
  auto &function_map = goto_model.goto_functions.function_map;
  const goto_programt &body = function_map.at(function).body;
  goto_programt original;
  original.copy_from(body);
  dfcc_write_summary_bodiest summary_bodies{
    goto_model.goto_functions, function_map.at("main").body, ns};
  if(body.equals(original))
    return {};
  std::optional<goto_programt> result{std::in_place};
  result->copy_from(body);
  return result;
}

TEST_CASE(
  "Write summary bodies replace and restore the bodies",
  "[core][goto-instrument][dfcc_write_summaries]")
{
  goto_modelt goto_model = get_goto_model_from_c(
    "int g;\n"
    "void __VERIFIER_record(int *p) { int t = g; *p = t + 1; }\n"
    "void __VERIFIER_leaf(int *p) { *p = 0; }\n"
    "void __VERIFIER_unknown(int **pp) { **pp = 1; __VERIFIER_leaf(*pp); }\n"
    "void __VERIFIER_uncalled(void) { g = 1; }\n"
    "struct S { int a; int b; };\n"
    "void __VERIFIER_member(struct S *s) { s->a = 1; }\n"
    "void user(int *p) { *p = 1; __VERIFIER_record(p); }\n"
    "void loop(void)\n"
    "{\n"
    "  int x;\n"
    "  int *p = &x;\n"
    "  struct S s;\n"
    "  user(&x);\n"
    "  __VERIFIER_member(&s);\n"
    "  __VERIFIER_unknown(&p);\n"
    "}\n"
    "void main() { __VERIFIER_uncalled(); }\n");
  const namespacet ns{goto_model.symbol_table};
  auto &function_map = goto_model.goto_functions.function_map;
  goto_programt record;
  record.copy_from(function_map.at("__VERIFIER_record").body);
  goto_programt leaf;
  leaf.copy_from(function_map.at("__VERIFIER_leaf").body);
  goto_programt unknown;
  unknown.copy_from(function_map.at("__VERIFIER_unknown").body);
  goto_programt uncalled;
  uncalled.copy_from(function_map.at("__VERIFIER_uncalled").body);
  goto_programt user;
  user.copy_from(function_map.at("user").body);

  {
    // The functions that the body of `loop` may call, directly or through
    // `user` or `__VERIFIER_unknown`, are summarized.
    dfcc_write_summary_bodiest summary_bodies{
      goto_model.goto_functions, function_map.at("loop").body, ns};
    const goto_programt &summary = function_map.at("__VERIFIER_record").body;
    REQUIRE(summary.instructions.size() == 2);
    REQUIRE(assigns(
      summary,
      [](const exprt &lhs)
      {
        return lhs.id() == ID_dereference &&
               is_symbol(
                 to_dereference_expr(lhs).pointer(), "__VERIFIER_record::p");
      }));
    REQUIRE(summary.instructions.back().is_end_function());
    // A function that writes a member of what its parameter points to
    // writes only that member.
    const goto_programt &member = function_map.at("__VERIFIER_member").body;
    REQUIRE(member.instructions.size() == 2);
    REQUIRE(assigns(
      member,
      [](const exprt &lhs)
      {
        return lhs.id() == ID_member &&
               to_member_expr(lhs).get_component_name() == "a" &&
               to_member_expr(lhs).compound().id() == ID_dereference;
      }));
    // A function that may write through a pointer the summary cannot name,
    // and a function DFCC instruments, keep their bodies.
    REQUIRE(function_map.at("__VERIFIER_unknown").body.equals(unknown));
    REQUIRE(function_map.at("user").body.equals(user));
    // A function that `loop` calls only through a function that keeps its
    // body is summarized as well.
    REQUIRE_FALSE(function_map.at("__VERIFIER_leaf").body.equals(leaf));
    // A function that `loop` cannot call keeps its body.
    REQUIRE(function_map.at("__VERIFIER_uncalled").body.equals(uncalled));
  }

  REQUIRE(function_map.at("__VERIFIER_record").body.equals(record));
  REQUIRE(function_map.at("__VERIFIER_leaf").body.equals(leaf));
}

TEST_CASE(
  "Write summary bodies havoc the objects the function may write",
  "[core][goto-instrument][dfcc_write_summaries]")
{
  SECTION("Through the pointers in a struct passed by value")
  {
    const auto body = summary_body_of(
      "struct S { int *p; };\n"
      "void __VERIFIER_s(struct S s) { *s.p = 1; }\n"
      "void main() { struct S s; __VERIFIER_s(s); }\n",
      "__VERIFIER_s");
    REQUIRE(body.has_value());
    REQUIRE(assigns(
      *body,
      [](const exprt &lhs)
      {
        if(lhs.id() != ID_dereference)
          return false;
        const exprt &pointer = to_dereference_expr(lhs).pointer();
        return pointer.id() == ID_member &&
               to_member_expr(pointer).get_component_name() == "p" &&
               is_symbol(to_member_expr(pointer).compound(), "__VERIFIER_s::s");
      }));
  }

  SECTION("Through a pointer to void, as bytes")
  {
    const auto body = summary_body_of(
      "void __VERIFIER_v(void *p) { " CPROVER_PREFIX
      "havoc_object(p); }\n"
      "void main() { int x; __VERIFIER_v(&x); }\n",
      "__VERIFIER_v");
    REQUIRE(body.has_value());
    REQUIRE(assigns(
      *body,
      [](const exprt &lhs)
      {
        if(lhs.id() != ID_dereference)
          return false;
        const exprt &pointer = to_dereference_expr(lhs).pointer();
        return pointer.id() == ID_typecast &&
               pointer.type() == pointer_type(char_type()) &&
               is_symbol(to_typecast_expr(pointer).op(), "__VERIFIER_v::p");
      }));
  }
}

TEST_CASE(
  "Write summary bodies return what the result may point to",
  "[core][goto-instrument][dfcc_write_summaries]")
{
  SECTION("A choice among a parameter and a global")
  {
    const auto body = summary_body_of(
      "int g;\n"
      "int *__VERIFIER_r(int *p, int n) { return n ? p : &g; }\n"
      "void main() { int x; __VERIFIER_r(&x, 1); }\n",
      "__VERIFIER_r");
    REQUIRE(body.has_value());
    const auto set_return_value = std::find_if(
      body->instructions.begin(),
      body->instructions.end(),
      [](const goto_programt::instructiont &instruction)
      { return instruction.is_set_return_value(); });
    REQUIRE(set_return_value != body->instructions.end());
    // A chain of nondeterministic choices among the candidates, ending in an
    // unconstrained pointer.
    bool returns_p = false;
    bool returns_g = false;
    const exprt *value = &set_return_value->return_value();
    while(value->id() == ID_if)
    {
      const exprt &candidate = to_if_expr(*value).true_case();
      returns_p |= is_symbol(candidate, "__VERIFIER_r::p");
      returns_g |= candidate.id() == ID_address_of &&
                   is_symbol(to_address_of_expr(candidate).object(), "g");
      value = &to_if_expr(*value).false_case();
    }
    REQUIRE(returns_p);
    REQUIRE(returns_g);
    REQUIRE(can_cast_expr<side_effect_expr_nondett>(*value));
  }

  SECTION("Not a pointer in a struct passed by value")
  {
    const auto body = summary_body_of(
      "struct S { int *p; };\n"
      "int *__VERIFIER_m(struct S s) { return s.p; }\n"
      "void main() { struct S s; __VERIFIER_m(s); }\n",
      "__VERIFIER_m");
    REQUIRE_FALSE(body.has_value());
  }

  SECTION("Not a struct that contains pointers")
  {
    const auto body = summary_body_of(
      "struct S { int *p; };\n"
      "struct S __VERIFIER_t(int *p) { struct S s; s.p = p; return s; }\n"
      "void main() { int x; __VERIFIER_t(&x); }\n",
      "__VERIFIER_t");
    REQUIRE_FALSE(body.has_value());
  }
}

/// The summary of `f` in \p code after adding the assignment `l = rhs` to its
/// body, where `l` is the local of `f` named `f::1::l` and \p rhs is built
/// from the namespace and `l`.
static dfcc_write_summaryt summary_with_assignment(
  const std::string &code,
  const std::function<exprt(const namespacet &, const symbol_exprt &)> &rhs)
{
  goto_modelt goto_model = get_goto_model_from_c(code);
  const namespacet ns{goto_model.symbol_table};
  const symbol_exprt l = ns.lookup("f::1::l").symbol_expr();
  goto_programt &body = goto_model.goto_functions.function_map.at("f").body;
  // the analysis is flow-insensitive, so the position does not matter
  body.insert_before(
    std::prev(body.instructions.end()),
    goto_programt::make_assignment(l, rhs(ns, l)));
  return summary_of(goto_model, "f");
}

TEST_CASE(
  "Write summaries of values read as another type",
  "[core][goto-instrument][dfcc_write_summaries]")
{
  // `*l.p = 2` writes through a pointer whose origins are those of `l`.
  const std::string code =
    "struct S { int *p; };\n"
    "void f(int *q, unsigned long n)\n"
    "{\n"
    "  struct S l;\n"
    "  struct S m;\n"
    "  m.p = q;\n"
    "  *l.p = 2;\n"
    "}\n"
    "void main() {}\n";

  SECTION("A byte update")
  {
    const auto summary = summary_with_assignment(
      code,
      [](const namespacet &ns, const symbol_exprt &l)
      {
        return byte_update_exprt{
          ID_byte_update_little_endian,
          l,
          from_integer(0, c_index_type()),
          ns.lookup("f::n").symbol_expr(),
          8};
      });
    REQUIRE(summary.unknown);
  }

  SECTION("A byte extract of another type")
  {
    const auto summary = summary_with_assignment(
      code,
      [](const namespacet &ns, const symbol_exprt &l)
      {
        return byte_extract_exprt{
          ID_byte_extract_little_endian,
          ns.lookup("f::n").symbol_expr(),
          from_integer(0, c_index_type()),
          8,
          l.type()};
      });
    REQUIRE(summary.unknown);
  }

  SECTION("A byte extract of the same type")
  {
    const auto summary = summary_with_assignment(
      code,
      [](const namespacet &ns, const symbol_exprt &l)
      {
        return byte_extract_exprt{
          ID_byte_extract_little_endian,
          ns.lookup("f::1::m").symbol_expr(),
          from_integer(0, c_index_type()),
          8,
          l.type()};
      });
    REQUIRE(summary.parameters == std::set<std::size_t>{0});
    REQUIRE_FALSE(summary.unknown);
  }

  SECTION("A member of a struct written with a value without pointers")
  {
    // unlike a member of a union, this keeps what the other members point to
    const auto summary = summary_of(
      "struct T { int *p; unsigned long x; };\n"
      "void f(int *q)\n"
      "{\n"
      "  struct T l;\n"
      "  l.p = q;\n"
      "  l.x = 1;\n"
      "  *l.p = 2;\n"
      "}\n"
      "void main() {}\n",
      "f");
    REQUIRE(summary.parameters == std::set<std::size_t>{0});
    REQUIRE_FALSE(summary.unknown);
  }
}
