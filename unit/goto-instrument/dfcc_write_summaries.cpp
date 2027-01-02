/*******************************************************************\

Module: Unit tests for the write summaries of the DFCC loop assigns
        inference

Author: Michael Tautschnig

\*******************************************************************/

#include <util/arith_tools.h>
#include <util/byte_operators.h>
#include <util/c_types.h>
#include <util/cprover_prefix.h>
#include <util/message.h>
#include <util/namespace.h>
#include <util/pointer_expr.h>
#include <util/std_code.h>
#include <util/std_expr.h>

#include <goto-programs/goto_inline.h>

#include <goto-instrument/contracts/dynamic-frames/dfcc_write_summaries.h>
#include <testing-utils/get_goto_model_from_c.h>
#include <testing-utils/use_catch.h>

#include <algorithm>
#include <functional>
#include <utility>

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

  SECTION("Statements that write nothing")
  {
    for(const irep_idt &statement :
        {ID_expression,
         ID_printf,
         ID_input,
         ID_output,
         ID_nondet,
         ID_asm,
         ID_fence,
         ID_user_specified_predicate,
         ID_user_specified_parameter_predicates,
         ID_user_specified_return_predicates})
    {
      INFO(id2string(statement));
      const auto summary = summary_with_other(
        code,
        statement,
        [](const namespacet &ns)
        { return exprt::operandst{ns.lookup("f::a").symbol_expr()}; });
      REQUIRE(summary.globals.empty());
      REQUIRE(summary.parameters.empty());
      REQUIRE_FALSE(summary.unknown);
    }
  }

  SECTION("Statements that write nothing, from C")
  {
    const auto summary = summary_of(
      "void f(int *a)\n"
      "{\n"
      "  (void)*a;\n"
      "  __asm__(\"nop\");\n"
      "  " CPROVER_PREFIX
      "input(\"in\", *a);\n"
      "  " CPROVER_PREFIX
      "output(\"out\", *a);\n"
      "}\n"
      "void main() {}\n",
      "f");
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

/// Whether \p program calls \p function.
static bool calls(const goto_programt &program, const irep_idt &function)
{
  for(const auto &instruction : program.instructions)
  {
    if(
      instruction.is_function_call() &&
      is_symbol(instruction.call_function(), function))
    {
      return true;
    }
  }
  return false;
}

/// The pointer that \p lhs writes through as a pointer to char, which the
/// loop assigns inference widens to the whole object, or nil.
static exprt char_pointer_of(const exprt &lhs)
{
  if(lhs.id() != ID_dereference)
    return nil_exprt{};
  const exprt &pointer = to_dereference_expr(lhs).pointer();
  if(pointer.id() != ID_typecast || pointer.type() != pointer_type(char_type()))
    return nil_exprt{};
  return to_typecast_expr(pointer).op();
}

/// The body of `main` in the program \p code, after
/// `dfcc_write_summary_bodiest` has replaced the calls of the functions whose
/// bodies it removes.
static goto_programt main_with_summaries(const std::string &code)
{
  goto_modelt goto_model = get_goto_model_from_c(code);
  const namespacet ns{goto_model.symbol_table};
  goto_programt program;
  program.copy_from(goto_model.goto_functions.function_map.at("main").body);
  dfcc_write_summary_bodiest summary_bodies{
    goto_model.goto_functions, program, ns};
  summary_bodies.apply(program);
  return program;
}

/// The body that `dfcc_write_summary_bodiest` gives \p function in the
/// program \p code, for inlining into `main`.
static goto_programt
body_for_inlining(const std::string &code, const irep_idt &function)
{
  goto_modelt goto_model = get_goto_model_from_c(code);
  const namespacet ns{goto_model.symbol_table};
  auto &function_map = goto_model.goto_functions.function_map;
  dfcc_write_summary_bodiest summary_bodies{
    goto_model.goto_functions, function_map.at("main").body, ns};
  goto_programt result;
  result.copy_from(function_map.at(function).body);
  return result;
}

TEST_CASE(
  "Write summary bodies remove and restore the bodies",
  "[core][goto-instrument][dfcc_write_summaries]")
{
  goto_modelt goto_model = get_goto_model_from_c(
    "int g;\n"
    "void __VERIFIER_record(int *p) { int t = g; *p = t + 1; }\n"
    "void __VERIFIER_leaf(int *p) { *p = 0; }\n"
    "void __VERIFIER_unknown(int **pp) { **pp = 1; __VERIFIER_leaf(*pp); }\n"
    "void __VERIFIER_uncalled(void) { g = 1; }\n"
    "void user(int *p) { *p = 1; __VERIFIER_record(p); }\n"
    "void loop(void)\n"
    "{\n"
    "  int x;\n"
    "  int *p = &x;\n"
    "  user(&x);\n"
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
    goto_programt program;
    program.copy_from(function_map.at("loop").body);
    dfcc_write_summary_bodiest summary_bodies{
      goto_model.goto_functions, program, ns};
    // The functions that `program` may call, directly or through `user` or
    // `__VERIFIER_unknown`, and whose summaries name what they write, lose
    // their bodies, so that inlining leaves their calls in place.
    REQUIRE_FALSE(function_map.at("__VERIFIER_record").body_available());
    // This includes a function that `program` calls only through a function
    // that keeps its body.
    REQUIRE_FALSE(function_map.at("__VERIFIER_leaf").body_available());
    // A function that may write through a pointer the summary cannot name,
    // and a function DFCC instruments, keep their bodies.
    REQUIRE(function_map.at("__VERIFIER_unknown").body.equals(unknown));
    REQUIRE(function_map.at("user").body.equals(user));
    // A function that `program` cannot call keeps its body.
    REQUIRE(function_map.at("__VERIFIER_uncalled").body.equals(uncalled));

    // After inlining, `apply` replaces the calls that remain by writes.
    null_message_handlert null_message_handler;
    goto_program_inline(
      goto_model.goto_functions, program, ns, null_message_handler);
    REQUIRE(calls(program, "__VERIFIER_record"));
    REQUIRE(calls(program, "__VERIFIER_leaf"));
    summary_bodies.apply(program);
    REQUIRE_FALSE(calls(program, "__VERIFIER_record"));
    REQUIRE_FALSE(calls(program, "__VERIFIER_leaf"));
    // `__VERIFIER_record(p)` in `user` writes what `p` points to.
    REQUIRE(assigns(
      program,
      [](const exprt &lhs)
      { return is_symbol(char_pointer_of(lhs), "user::p"); }));
  }

  REQUIRE(function_map.at("__VERIFIER_record").body.equals(record));
  REQUIRE(function_map.at("__VERIFIER_leaf").body.equals(leaf));
}

TEST_CASE(
  "Functions that keep their bodies write what their summary knows of",
  "[core][goto-instrument][dfcc_write_summaries]")
{
  // The write through `pp` makes the summary unknown, the write through `p`
  // is known.
  const std::string code =
    "void __VERIFIER_mixed(int *p, int **pp) { *p = 0; **pp = 1; }\n"
    "void main() { int x; int *q = &x; __VERIFIER_mixed(&x, &q); }\n";
  goto_programt original;
  original.copy_from(get_goto_model_from_c(code)
                       .goto_functions.function_map.at("__VERIFIER_mixed")
                       .body);
  const goto_programt body = body_for_inlining(code, "__VERIFIER_mixed");
  // A write through `p`, followed by the original body.
  REQUIRE(body.instructions.size() == original.instructions.size() + 1);
  REQUIRE(body.instructions.front().is_assign());
  REQUIRE(is_symbol(
    char_pointer_of(body.instructions.front().assign_lhs()),
    "__VERIFIER_mixed::p"));
  goto_programt rest;
  rest.copy_from(body);
  rest.instructions.pop_front();
  REQUIRE(rest.equals(original));
}

TEST_CASE(
  "Write summaries at calls write the objects the function may write",
  "[core][goto-instrument][dfcc_write_summaries]")
{
  const std::string types = "struct T { int a; int b; };\n";
  const std::string write = "void __VERIFIER_w(int *p) { *p = 1; }\n";

  SECTION("Through the pointers in a struct passed by value")
  {
    const goto_programt program = main_with_summaries(
      "struct S { int *p; };\n"
      "void __VERIFIER_s(struct S s) { *s.p = 1; }\n"
      "void main() { struct S s; __VERIFIER_s(s); }\n");
    REQUIRE_FALSE(calls(program, "__VERIFIER_s"));
    REQUIRE(assigns(
      program,
      [](const exprt &lhs)
      {
        const exprt pointer = char_pointer_of(lhs);
        return pointer.id() == ID_member &&
               to_member_expr(pointer).get_component_name() == "p" &&
               is_symbol(to_member_expr(pointer).compound(), "main::1::s");
      }));
  }

  SECTION("Through a pointer to void")
  {
    const goto_programt program =
      main_with_summaries("void __VERIFIER_v(void *p) { " CPROVER_PREFIX
                          "havoc_object(p); }\n"
                          "void main() { int x; __VERIFIER_v(&x); }\n");
    REQUIRE_FALSE(calls(program, "__VERIFIER_v"));
    REQUIRE(assigns(
      program,
      [](const exprt &lhs)
      {
        const exprt pointer = char_pointer_of(lhs);
        return pointer.id() == ID_address_of &&
               is_symbol(to_address_of_expr(pointer).object(), "main::1::x");
      }));
  }

  SECTION("Through the address of a member of a variable")
  {
    // The whole variable, as the alias analysis of the inference cannot name
    // what `&s.b` points to.
    const goto_programt program = main_with_summaries(
      types + write + "void main() { struct T s; __VERIFIER_w(&s.b); }\n");
    REQUIRE_FALSE(calls(program, "__VERIFIER_w"));
    REQUIRE(assigns(
      program,
      [](const exprt &lhs)
      {
        const exprt pointer = char_pointer_of(lhs);
        return pointer.id() == ID_address_of &&
               is_symbol(to_address_of_expr(pointer).object(), "main::1::s");
      }));
  }

  SECTION("Through the address of a member of what a pointer points to")
  {
    const goto_programt program = main_with_summaries(
      types + write +
      "void main() { struct T s; struct T *q = &s; __VERIFIER_w(&q->b); }\n");
    REQUIRE_FALSE(calls(program, "__VERIFIER_w"));
    REQUIRE(assigns(
      program,
      [](const exprt &lhs)
      { return is_symbol(char_pointer_of(lhs), "main::1::q"); }));
  }
}

TEST_CASE(
  "Write summaries at calls return what the result may point to",
  "[core][goto-instrument][dfcc_write_summaries]")
{
  SECTION("A choice among an argument and a global")
  {
    const goto_programt program = main_with_summaries(
      "int g;\n"
      "int *__VERIFIER_r(int *p, int n) { return n ? p : &g; }\n"
      "void main() { int x; int *r = __VERIFIER_r(&x, 1); }\n");
    REQUIRE_FALSE(calls(program, "__VERIFIER_r"));
    const auto assignment = std::find_if(
      program.instructions.begin(),
      program.instructions.end(),
      [](const goto_programt::instructiont &instruction) {
        return instruction.is_assign() &&
               instruction.assign_rhs().id() == ID_if;
      });
    REQUIRE(assignment != program.instructions.end());
    // A chain of nondeterministic choices among the candidates, ending in an
    // unconstrained pointer.
    bool returns_x = false;
    bool returns_g = false;
    const exprt *value = &assignment->assign_rhs();
    while(value->id() == ID_if)
    {
      const exprt &candidate = to_if_expr(*value).true_case();
      returns_x |=
        candidate.id() == ID_address_of &&
        is_symbol(to_address_of_expr(candidate).object(), "main::1::x");
      returns_g |= candidate.id() == ID_address_of &&
                   is_symbol(to_address_of_expr(candidate).object(), "g");
      value = &to_if_expr(*value).false_case();
    }
    REQUIRE(returns_x);
    REQUIRE(returns_g);
    REQUIRE(can_cast_expr<side_effect_expr_nondett>(*value));
  }

  SECTION("Not a pointer in a struct passed by value")
  {
    const std::string code =
      "struct S { int *p; };\n"
      "int *__VERIFIER_m(struct S s) { return s.p; }\n"
      "void main() { struct S s; __VERIFIER_m(s); }\n";
    REQUIRE(calls(main_with_summaries(code), "__VERIFIER_m"));
    REQUIRE(body_for_inlining(code, "__VERIFIER_m")
              .equals(get_goto_model_from_c(code)
                        .goto_functions.function_map.at("__VERIFIER_m")
                        .body));
  }

  SECTION("Not a struct that contains pointers")
  {
    const std::string code =
      "struct S { int *p; };\n"
      "struct S __VERIFIER_t(int *p) { struct S s; s.p = p; return s; }\n"
      "void main() { int x; __VERIFIER_t(&x); }\n";
    REQUIRE(calls(main_with_summaries(code), "__VERIFIER_t"));
    REQUIRE(body_for_inlining(code, "__VERIFIER_t")
              .equals(get_goto_model_from_c(code)
                        .goto_functions.function_map.at("__VERIFIER_t")
                        .body));
  }
}

/// The summary of `f` in the program \p code, after adding the assignment
/// `lhs = rhs` to the body of `f`, where \p assignment builds `lhs` and `rhs`
/// from the namespace.
static dfcc_write_summaryt summary_with_assignment(
  const std::string &code,
  const std::function<std::pair<exprt, exprt>(const namespacet &)> &assignment)
{
  goto_modelt goto_model = get_goto_model_from_c(code);
  const namespacet ns{goto_model.symbol_table};
  const auto lhs_rhs = assignment(ns);
  goto_programt &body = goto_model.goto_functions.function_map.at("f").body;
  // the analysis is flow-insensitive, so the position does not matter
  body.insert_before(
    std::prev(body.instructions.end()),
    goto_programt::make_assignment(lhs_rhs.first, lhs_rhs.second));
  return summary_of(goto_model, "f");
}

TEST_CASE(
  "Write summaries of values written or read as another type",
  "[core][goto-instrument][dfcc_write_summaries]")
{
  // In each program, `f` writes through a pointer that it reads from a local
  // after part of that local has been written or read as another type. The
  // pointer is the parameter `q`, or bytes made from it, so the summary must
  // say that `f` writes through `q`, or that its writes are unknown.
  const std::string types =
    "struct B { int *p; };\n"
    "struct D { struct B b; int x; };\n"
    "struct E { long x; struct B b; };\n"
    "struct T { int *p; long n; };\n"
    "union U { int *p; unsigned long l; };\n";

  SECTION("A pointer stored through a member of a union")
  {
    const auto summary = summary_of(
      types +
        "void f(int *q) { union U u; u.p = q; *u.p = 2; }\n"
        "void main() {}\n",
      "f");
    REQUIRE(summary.parameters == std::set<std::size_t>{0});
    REQUIRE_FALSE(summary.unknown);
  }

  SECTION("An integer stored through a member of a union")
  {
    const auto summary = summary_of(
      types +
        "void f(int *q) { union U u; u.l = (unsigned long)q; *u.p = 2; }\n"
        "void main() {}\n",
      "f");
    REQUIRE(summary.unknown);
  }

  SECTION("An integer in a union literal")
  {
    const auto summary = summary_of(
      types +
        "void f(int *q) { union U u = {.l = (unsigned long)q}; *u.p = 2; }\n"
        "void main() {}\n",
      "f");
    REQUIRE(summary.unknown);
  }

  SECTION("A pointer in a union literal")
  {
    const auto summary = summary_of(
      types +
        "void f(int *q) { union U u = {.p = q}; *u.p = 2; }\n"
        "void main() {}\n",
      "f");
    REQUIRE(summary.parameters == std::set<std::size_t>{0});
    REQUIRE_FALSE(summary.unknown);
  }

  SECTION("An integer stored through the address of a member of a union")
  {
    const auto summary = summary_of(
      types +
        "void f(int *q)\n"
        "{\n"
        "  union U u;\n"
        "  unsigned long *pl = &u.l;\n"
        "  *pl = (unsigned long)q;\n"
        "  *u.p = 2;\n"
        "}\n"
        "void main() {}\n",
      "f");
    REQUIRE(summary.unknown);
  }

  SECTION("An integer stored through an array member of a union")
  {
    const auto summary = summary_of(
      types +
        "void f(int *q)\n"
        "{\n"
        "  union { int *p; unsigned long a[1]; } u;\n"
        "  unsigned long *pl = u.a;\n"
        "  *pl = (unsigned long)q;\n"
        "  *u.p = 2;\n"
        "}\n"
        "void main() {}\n",
      "f");
    REQUIRE(summary.unknown);
  }

  SECTION("An integer stored through a cast pointer")
  {
    const auto summary = summary_of(
      types +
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

  SECTION("An integer stored through a pointer that a callee casts")
  {
    const auto summary = summary_of(
      types +
        "unsigned long *h(int **a) { return (unsigned long *)a; }\n"
        "void f(int *q)\n"
        "{\n"
        "  int *p;\n"
        "  *h(&p) = (unsigned long)q;\n"
        "  *p = 2;\n"
        "}\n"
        "void main() {}\n",
      "f");
    REQUIRE(summary.unknown);
  }

  SECTION("An integer stored through a pointer that a callee moves")
  {
    // `h(&t.n)` points to `t.p`.
    const auto summary = summary_of(
      types +
        "long *h(long *a) { return a - 1; }\n"
        "void f(int *q)\n"
        "{\n"
        "  struct T t;\n"
        "  *h(&t.n) = (long)q;\n"
        "  *t.p = 2;\n"
        "}\n"
        "void main() {}\n",
      "f");
    REQUIRE(summary.unknown);
  }

  SECTION("A pointer loaded from an integer through a cast pointer")
  {
    const auto summary = summary_of(
      types +
        "void f(int *q)\n"
        "{\n"
        "  unsigned long l = (unsigned long)q;\n"
        "  **(int **)&l = 2;\n"
        "}\n"
        "void main() {}\n",
      "f");
    REQUIRE(summary.unknown);
  }

  SECTION("A pointer loaded at a position that holds an integer")
  {
    // `b->p` is `e.x`.
    const auto summary = summary_of(
      types +
        "void f(int *q)\n"
        "{\n"
        "  struct E e;\n"
        "  e.x = (long)q;\n"
        "  struct B *b = (struct B *)&e;\n"
        "  *b->p = 2;\n"
        "}\n"
        "void main() {}\n",
      "f");
    REQUIRE(summary.unknown);
  }

  SECTION("An integer stored through a pointer moved off its member")
  {
    // `pn - 1` points to `t.p`.
    const auto summary = summary_of(
      types +
        "void f(int *q)\n"
        "{\n"
        "  struct T t;\n"
        "  long *pn = &t.n;\n"
        "  *(pn - 1) = (long)q;\n"
        "  *t.p = 2;\n"
        "}\n"
        "void main() {}\n",
      "f");
    REQUIRE(summary.unknown);
  }

  SECTION("Bytes written through a pointer to char")
  {
    // The summary is unknown, but still knows of the write through `q`.
    const auto summary = summary_of(
      types +
        "void f(int *q)\n"
        "{\n"
        "  struct B s;\n"
        "  char *c = (char *)&s;\n"
        "  for(int i = 0; i < sizeof(s); ++i)\n"
        "    c[i] = 0;\n"
        "  s.p = q;\n"
        "  *s.p = 2;\n"
        "}\n"
        "void main() {}\n",
      "f");
    REQUIRE(summary.unknown);
    REQUIRE(summary.parameters == std::set<std::size_t>{0});
  }

  SECTION("A pointer passed through a pointer to void")
  {
    const auto summary = summary_of(
      types +
        "void f(int *q)\n"
        "{\n"
        "  int *p = q;\n"
        "  void *v = &p;\n"
        "  int **pp = v;\n"
        "  **pp = 2;\n"
        "}\n"
        "void main() {}\n",
      "f");
    REQUIRE(summary.parameters == std::set<std::size_t>{0});
    REQUIRE_FALSE(summary.unknown);
  }

  SECTION("A pointer loaded through a pointer to the first member")
  {
    const auto summary = summary_of(
      types +
        "void f(int *q)\n"
        "{\n"
        "  struct D d;\n"
        "  d.b.p = q;\n"
        "  struct B *b = (struct B *)&d;\n"
        "  *b->p = 2;\n"
        "}\n"
        "void main() {}\n",
      "f");
    REQUIRE(summary.parameters == std::set<std::size_t>{0});
    REQUIRE_FALSE(summary.unknown);
  }

  SECTION("An integer stored through a pointer to a member without pointers")
  {
    const auto summary = summary_of(
      types +
        "void f(int *q)\n"
        "{\n"
        "  struct T t;\n"
        "  long *pn = &t.n;\n"
        "  *pn = 5;\n"
        "  t.p = q;\n"
        "  *t.p = 2;\n"
        "}\n"
        "void main() {}\n",
      "f");
    REQUIRE(summary.parameters == std::set<std::size_t>{0});
    REQUIRE_FALSE(summary.unknown);
  }

  SECTION("A member of a struct written with a value without pointers")
  {
    // unlike a member of a union, this keeps what the other members point to
    const auto summary = summary_of(
      types +
        "void f(int *q) { struct T t; t.p = q; t.n = 1; *t.p = 2; }\n"
        "void main() {}\n",
      "f");
    REQUIRE(summary.parameters == std::set<std::size_t>{0});
    REQUIRE_FALSE(summary.unknown);
  }

  SECTION("A member of a union without pointers")
  {
    const auto summary = summary_of(
      types +
        "void f(int *q)\n"
        "{\n"
        "  struct { int *p; union { long l; int i; } v; } t;\n"
        "  t.p = q;\n"
        "  t.v.i = 1;\n"
        "  *t.p = 2;\n"
        "}\n"
        "void main() {}\n",
      "f");
    REQUIRE(summary.parameters == std::set<std::size_t>{0});
    REQUIRE_FALSE(summary.unknown);
  }

  SECTION("Pointer arithmetic within an array")
  {
    const auto summary = summary_of(
      types +
        "void f(int *q)\n"
        "{\n"
        "  int *a[2];\n"
        "  a[1] = q;\n"
        "  int **pp = a;\n"
        "  **(pp + 1) = 2;\n"
        "}\n"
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
}

TEST_CASE(
  "Write summaries of byte operations, type casts and unions",
  "[core][goto-instrument][dfcc_write_summaries]")
{
  // `*l.p = 2` writes through a pointer whose origins are those of `l`, and
  // `m.p` and `u.p` point to what `q` points to.
  const std::string code =
    "struct S { int *p; };\n"
    "union U { int *p; unsigned long n; };\n"
    "void f(int *q, unsigned long n, unsigned long i)\n"
    "{\n"
    "  struct S l;\n"
    "  struct S m;\n"
    "  union U u;\n"
    "  m.p = q;\n"
    "  u.p = q;\n"
    "  *l.p = 2;\n"
    "}\n"
    "void main() {}\n";
  const auto symbol = [](const namespacet &ns, const char *name)
  { return ns.lookup(name).symbol_expr(); };
  using assignmentt = std::pair<exprt, exprt>;

  SECTION("A byte update")
  {
    const auto summary = summary_with_assignment(
      code,
      [&](const namespacet &ns)
      {
        const symbol_exprt l = symbol(ns, "f::1::l");
        const byte_update_exprt update{
          ID_byte_update_little_endian,
          l,
          from_integer(0, c_index_type()),
          symbol(ns, "f::n"),
          8};
        return assignmentt{l, update};
      });
    REQUIRE(summary.unknown);
  }

  SECTION("A byte update of the whole object")
  {
    const auto summary = summary_with_assignment(
      code,
      [&](const namespacet &ns)
      {
        const symbol_exprt l = symbol(ns, "f::1::l");
        const byte_update_exprt update{
          ID_byte_update_little_endian,
          l,
          from_integer(0, c_index_type()),
          symbol(ns, "f::1::m"),
          8};
        return assignmentt{l, update};
      });
    REQUIRE(summary.parameters == std::set<std::size_t>{0});
    REQUIRE_FALSE(summary.unknown);
  }

  SECTION("A byte extract of another type")
  {
    const auto summary = summary_with_assignment(
      code,
      [&](const namespacet &ns)
      {
        const symbol_exprt l = symbol(ns, "f::1::l");
        const byte_extract_exprt extract{
          ID_byte_extract_little_endian,
          symbol(ns, "f::n"),
          from_integer(0, c_index_type()),
          8,
          l.type()};
        return assignmentt{l, extract};
      });
    REQUIRE(summary.unknown);
  }

  SECTION("A byte extract of the same type")
  {
    const auto summary = summary_with_assignment(
      code,
      [&](const namespacet &ns)
      {
        const symbol_exprt l = symbol(ns, "f::1::l");
        const byte_extract_exprt extract{
          ID_byte_extract_little_endian,
          symbol(ns, "f::1::m"),
          from_integer(0, c_index_type()),
          8,
          l.type()};
        return assignmentt{l, extract};
      });
    REQUIRE(summary.parameters == std::set<std::size_t>{0});
    REQUIRE_FALSE(summary.unknown);
  }

  SECTION("A byte extract of the same type at another offset")
  {
    for(const bool symbolic : {false, true})
    {
      INFO("symbolic offset: " << symbolic);
      const auto summary = summary_with_assignment(
        code,
        [&](const namespacet &ns)
        {
          const symbol_exprt l = symbol(ns, "f::1::l");
          const exprt offset =
            symbolic ? exprt{typecast_exprt{symbol(ns, "f::i"), c_index_type()}}
                     : exprt{from_integer(1, c_index_type())};
          const byte_extract_exprt extract{
            ID_byte_extract_little_endian,
            symbol(ns, "f::1::m"),
            offset,
            8,
            l.type()};
          return assignmentt{l, extract};
        });
      REQUIRE(summary.unknown);
    }
  }

  SECTION("A byte extract as an lvalue")
  {
    const auto summary = summary_with_assignment(
      code,
      [&](const namespacet &ns)
      {
        const symbol_exprt n = symbol(ns, "f::n");
        const byte_extract_exprt extract{
          ID_byte_extract_little_endian,
          symbol(ns, "f::1::l"),
          from_integer(0, c_index_type()),
          8,
          n.type()};
        return assignmentt{extract, n};
      });
    REQUIRE(summary.unknown);
  }

  SECTION("A type cast as an lvalue")
  {
    const auto summary = summary_with_assignment(
      code,
      [&](const namespacet &ns)
      {
        const symbol_exprt n = symbol(ns, "f::n");
        return assignmentt{typecast_exprt{symbol(ns, "f::1::l"), n.type()}, n};
      });
    REQUIRE(summary.unknown);
  }

  SECTION("An update of a member of a union")
  {
    // `l.p = with(u, member, value).p`
    for(const bool pointer : {false, true})
    {
      INFO("pointer member: " << pointer);
      const auto summary = summary_with_assignment(
        code,
        [&](const namespacet &ns)
        {
          const symbol_exprt l = symbol(ns, "f::1::l");
          exprt member{ID_member_name};
          member.set(ID_component_name, pointer ? "p" : "n");
          const exprt value =
            pointer ? exprt{symbol(ns, "f::q")} : exprt{symbol(ns, "f::n")};
          const with_exprt with{symbol(ns, "f::1::u"), member, value};
          const typet &type = pointer_type(signed_int_type());
          return assignmentt{
            member_exprt{l, "p", type}, member_exprt{with, "p", type}};
        });
      if(pointer)
      {
        REQUIRE(summary.parameters == std::set<std::size_t>{0});
        REQUIRE_FALSE(summary.unknown);
      }
      else
        REQUIRE(summary.unknown);
    }
  }
}
