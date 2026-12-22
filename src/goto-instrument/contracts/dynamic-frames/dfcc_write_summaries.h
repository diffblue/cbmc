/*******************************************************************\

Module: Dynamic frame condition checking

Author: Felipe R. Monteiro, felisous@amazon.com

\*******************************************************************/

/// \file
/// Summaries of the writes of the functions that DFCC does not instrument,
/// used by the loop assigns inference instead of their bodies.

#ifndef CPROVER_GOTO_INSTRUMENT_CONTRACTS_DYNAMIC_FRAMES_DFCC_WRITE_SUMMARIES_H
#define CPROVER_GOTO_INSTRUMENT_CONTRACTS_DYNAMIC_FRAMES_DFCC_WRITE_SUMMARIES_H

#include <util/invariant.h>
#include <util/irep.h>

#include <goto-programs/goto_program.h>

#include <map>
#include <set>
#include <unordered_map>
#include <utility>
#include <vector>

class dereference_exprt;
class goto_functionst;
class namespacet;

/// The objects a pointer-valued expression of a function may point into,
/// flow-insensitively: globals, locals of the function (including its
/// parameter variables), the objects its parameters point to on entry, or
/// objects the analysis cannot name (`unknown`).
struct dfcc_originst
{
  std::set<irep_idt> globals;
  /// The locals, each with the type of the object at the position in it that
  /// the pointers point to, or nil if the analysis does not know that
  /// position. An access as another type may read or write the bytes of a
  /// value as a value of another type, see `dfcc_write_summariest::fits`.
  std::set<std::pair<irep_idt, typet>> locals;
  std::set<std::size_t> parameters;
  bool unknown = false;

  /// Add \p other to this. Returns true if this changed.
  bool merge(const dfcc_originst &other);

  bool operator==(const dfcc_originst &other) const
  {
    return globals == other.globals && locals == other.locals &&
           parameters == other.parameters && unknown == other.unknown;
  }
};

/// What a function, its callees included, may write outside its own locals,
/// and what its result may point to.
struct dfcc_write_summaryt
{
  /// Globals it may write, whole.
  std::set<irep_idt> globals;
  /// Parameters through which it may write, into the whole object they point
  /// to on entry.
  std::set<std::size_t> parameters;
  /// It may write through a pointer whose target the analysis cannot name.
  bool unknown = false;
  dfcc_originst result;

  bool operator==(const dfcc_write_summaryt &other) const
  {
    return globals == other.globals && parameters == other.parameters &&
           unknown == other.unknown && result == other.result;
  }
};

/// Computes `dfcc_write_summaryt`s, flow-insensitively, over the bodies in a
/// `goto_functionst`.
///
/// The analysis only tracks the origins of values with pointers, so it must
/// not miss where the bytes of a value without pointers are read as a
/// pointer. Such bytes can only come from the locals of a function, as the
/// analysis takes the pointers loaded from other objects to point anywhere.
/// The contents of a local are unknown once a part of it is written in a way
/// that may put bytes of a value without pointers where it has a pointer:
/// through a member of a union with pointers (unless the value is a
/// pointer), through a byte extract or a type cast, or through a pointer at
/// a position whose type does not fit the access (see `fits`). Reading a
/// value with pointers through a pointer at such a position gives unknown
/// origins.
class dfcc_write_summariest
{
public:
  dfcc_write_summariest(
    const goto_functionst &goto_functions,
    const namespacet &ns)
    : goto_functions(goto_functions), ns(ns)
  {
  }

  /// The summaries of \p roots and of every function they call, transitively.
  void compute(const std::vector<irep_idt> &roots);

  /// The summary of \p id, which `compute` must have been called for.
  const dfcc_write_summaryt &operator[](const irep_idt &id) const
  {
    auto entry = summaries.find(id);
    PRECONDITION(entry != summaries.end());
    return entry->second;
  }

  /// Whether a value of \p type contains pointers.
  bool has_pointers(const typet &type);

private:
  const goto_functionst &goto_functions;
  const namespacet &ns;
  std::vector<irep_idt> functions;
  std::map<irep_idt, dfcc_write_summaryt> summaries;
  std::unordered_map<typet, bool, irep_hash> pointer_types;

  // State of the function being analyzed.
  std::map<irep_idt, dfcc_originst> variables;
  dfcc_write_summaryt current;
  bool variables_changed = false;

  bool has_body(const irep_idt &id) const;
  const goto_programt &body_of(const irep_idt &id) const;
  bool is_global(const irep_idt &id) const;

  dfcc_write_summaryt analyze(const irep_idt &id);
  void analyze(const goto_programt::instructiont &instruction);
  void call(const goto_programt::instructiont &instruction);

  /// Records that \p content may be written into the objects of \p target.
  void write_through(const dfcc_originst &target, const dfcc_originst &content);

  /// Records an assignment of \p content to \p lhs.
  void write(const exprt &lhs, const dfcc_originst &content);

  /// Records an assignment of \p content to \p lhs, which is part of the
  /// lvalue that an assignment writes a value of type \p written to.
  /// \p reinterprets tells whether that may put the bytes of a value without
  /// pointers where the object of \p lhs has a pointer.
  void write(
    const exprt &lhs,
    const dfcc_originst &content,
    const typet &written,
    bool reinterprets);

  /// Whether assigning a value of type \p written to \p lhs, a member, index,
  /// byte extract or type cast of an object, may put the bytes of a value
  /// without pointers where that object has a pointer.
  bool may_reinterpret(const exprt &lhs, const typet &written);

  /// Whether an access as \p type at a position whose type is \p view, as in
  /// `dfcc_originst::locals`, accesses the object at that position, or its
  /// first member or element, recursively. A nil \p view fits no type.
  bool fits(const typet &type, const typet &view) const;

  /// The objects whose address is `&object`.
  dfcc_originst object_origins(const exprt &object);

  /// The objects the pointers in the value of \p expr may point into.
  dfcc_originst origins(const exprt &expr);

  /// The objects the pointers in the value that \p load reads from memory may
  /// point into.
  dfcc_originst loaded_origins(const dereference_exprt &load);

  /// The objects the result of \p arithmetic, a pointer plus or minus an
  /// offset, may point into.
  dfcc_originst moved_origins(const exprt &arithmetic);

  /// The objects the pointers in the value of \p expr, a byte extract or
  /// update, a union literal, or an update of a member of a union, may point
  /// into.
  dfcc_originst reinterpreted_origins(const exprt &expr);
};

/// While it lives, replaces the bodies of the functions that DFCC does not
/// instrument (`dfcc_is_cprover_function_symbol`) and that a given program
/// may call, so that inlining them into the copy that the inference works on
/// is cheap: a tool may instrument every instruction of a loop with calls to
/// such functions (for example Kani's aliasing checks), and inlining their
/// bodies can then run out of memory. Their writes are not checked against a
/// write set, but the objects they write must still be havocked.
///
/// The body of a function whose summary names all objects it may write is
/// removed, so that inlining leaves its calls in place, and `apply` replaces
/// each of these calls by writes of nondeterministic values to:
/// - each global the function or its callees may write;
/// - the whole object that each pointer argument points to that they may
///   write through;
/// - the lhs of the call, which may point to the objects the result may point
///   to.
/// These writes name the objects through the arguments of the call. Writing
/// them through the parameters of the function, after inlining has assigned
/// the arguments to them, would leave the inference with what its alias
/// analysis knows about the parameters, which does not include what the
/// address of a member of a variable points to.
///
/// A function whose summary does not name all of the objects it may write
/// keeps its body, but writes to the globals and objects of parameters that
/// the summary does name are added in front of it: the inference does not see
/// all writes of an inlined body (for example those through a pointer loaded
/// from memory, see #9393), and keeping the body must not write less than
/// applying the summary would.
///
/// The bodies are restored on destruction.
class dfcc_write_summary_bodiest
{
public:
  /// Replaces the bodies of the functions DFCC does not instrument that
  /// \p program may call, directly or through the functions it calls. Only
  /// those can be inlined into \p program, and summarizing every function of
  /// a large program, for every function with loops, is costly.
  /// \param goto_functions: the functions whose bodies may be replaced; the
  ///   bodies are restored on destruction
  /// \param program: the body that the functions will be inlined into; the
  ///   walk follows direct calls through instrumented and uninstrumented
  ///   callees alike
  /// \param ns: the namespace of \p goto_functions
  dfcc_write_summary_bodiest(
    goto_functionst &goto_functions,
    const goto_programt &program,
    const namespacet &ns);

  ~dfcc_write_summary_bodiest();

  dfcc_write_summary_bodiest(const dfcc_write_summary_bodiest &) = delete;
  dfcc_write_summary_bodiest &
  operator=(const dfcc_write_summary_bodiest &) = delete;

  /// Replaces each call in \p program of a function whose body this removed
  /// by the writes of its summary, see above.
  /// \param [in,out] program: the program the functions have been inlined
  ///   into
  void apply(goto_programt &program);

private:
  goto_functionst &goto_functions;
  const namespacet &ns;
  dfcc_write_summariest summaries;
  /// The functions whose bodies this removed.
  std::set<irep_idt> summarized;
  std::vector<std::pair<irep_idt, goto_programt>> saved;
};

#endif
