/*******************************************************************\

Module: Over-approximative uncaught exceptions analysis

Author: Cristina David

\*******************************************************************/

/// \file
/// Over-approximative uncaught exceptions analysis

#ifndef CPROVER_ANALYSES_UNCAUGHT_EXCEPTIONS_ANALYSIS_H
#define CPROVER_ANALYSES_UNCAUGHT_EXCEPTIONS_ANALYSIS_H

#include <map>
#include <set>

#include <goto-programs/class_hierarchy.h>
#include <goto-programs/goto_program.h>

class goto_functionst;
class namespacet;
class pointer_typet;

/// defines the domain used by the uncaught  exceptions analysis
class uncaught_exceptions_analysist;

class uncaught_exceptions_domaint
{
 public:
  void transform(const goto_programt::const_targett,
                 uncaught_exceptions_analysist &,
                 const namespacet &);

  void join(const irep_idt &);
  void join(const std::set<irep_idt> &);
  void join(const std::vector<irep_idt> &);

  void make_top()
  {
    thrown.clear();
    java_try_blocks.clear();
    java_dispatched.clear();
    java_values.clear();
  }

  static irep_idt get_exception_type(const pointer_typet &);

  static exprt get_exception_symbol(const exprt &exor);

  /// The element of the analysis of Java programs that stands for an
  /// exception of unknown class, for instance one that a method parameter
  /// refers to.  Only a catch-any handler (that of a finally block) is known
  /// to catch it: neither the static type of a reference nor, with an
  /// incomplete class hierarchy, `catch (Throwable t)` bounds the classes of
  /// the objects it may refer to in JBMC's model.
  static const irep_idt &unknown_java_exception();

  /// Java: compute the exceptions that may leave the body \p goto_program of
  /// a function (see get_elements), following how the exception lowering
  /// (remove_exceptionst::instrument_exceptions) dispatches the exceptions
  /// of its throws and calls to the handlers of the try blocks around them
  /// in program order.  An exception is identified by the class of the
  /// thrown object when the analysis knows it (an object that the function
  /// allocates, or one that a handler of the function caught and that it
  /// rethrows, as a finally block does), else by unknown_java_exception().
  void transform_java_function(
    const goto_programt &goto_program,
    uncaught_exceptions_analysist &uea,
    const namespacet &ns);

  const std::set<irep_idt>  &get_elements() const;

  void operator()(const namespacet &ns);

private:
  std::set<irep_idt> thrown;
  class_hierarchyt class_hierarchy;

  /// A handler of a Java try block: an entry of a CATCH-PUSH
  struct java_handlert
  {
    /// the identifier of the class that the handler catches, empty for a
    /// catch-any handler
    irep_idt tag;
    /// the first instruction of the handler
    const goto_programt::instructiont *target;
  };

  /// Java: the handlers of the CATCH-PUSHes that the scan has passed and
  /// whose CATCH-POP it has not, innermost last
  std::vector<std::vector<java_handlert>> java_try_blocks;

  /// Java: for each handler of the function, by its first instruction, the
  /// exceptions that the exception lowering may dispatch to it
  std::map<const goto_programt::instructiont *, std::set<irep_idt>>
    java_dispatched;

  /// Java: for each local variable of reference type whose values the
  /// analysis follows, the exceptions that it may refer to
  std::map<irep_idt, std::set<irep_idt>> java_values;

  /// Java: for each class that a handler catches, the class and its
  /// subclasses
  std::map<irep_idt, std::set<irep_idt>> java_caught_classes;

  struct java_function_infot;

  /// Java: how the local variables of \p goto_program get their values, and
  /// which landing pads the dispatch of an exception to a handler reaches
  static java_function_infot collect_java_function_info(
    const goto_programt &goto_program,
    const namespacet &ns);

  /// Java: compute java_values from the definitions in \p info and the
  /// exceptions dispatched to the handlers so far
  void java_update_values(const java_function_infot &info);

  /// Java: the transformer of the instruction \p from, which
  /// transform_java_function applies in program order
  void transform_java(
    const goto_programt::const_targett from,
    uncaught_exceptions_analysist &uea);

  /// Java: the exceptions that the object which \p expr evaluates to may be
  /// (see java_values)
  std::set<irep_idt> java_exceptions_of(const exprt &expr) const;

  /// Java: whether the handler with tag \p tag catches every object of
  /// class \p exception, using the class hierarchy of the exception
  /// lowering's instanceof checks
  bool java_handler_catches(
    const irep_idt &tag,
    const irep_idt &exception,
    const uncaught_exceptions_analysist &uea);

  /// Java: record that the exceptions \p exceptions may be in flight at the
  /// current position, where the exception lowering dispatches them to the
  /// handlers of the try blocks around it, innermost first, up to the
  /// innermost catch-any handler (remove_exceptionst::
  /// add_exception_dispatch_sequence), or else out of the function
  void java_dispatch(
    const std::set<irep_idt> &exceptions,
    const uncaught_exceptions_analysist &uea);
};

/// computes in exceptions_map an overapproximation of the  exceptions thrown by
/// each method
class uncaught_exceptions_analysist
{
public:
  typedef std::map<irep_idt, std::set<irep_idt>> exceptions_mapt;

  uncaught_exceptions_analysist() = default;

  /// Analyse Java goto programs, deciding with \p class_hierarchy which
  /// handlers catch an exception; it must be the class hierarchy of the
  /// instanceof checks of the exception lowering.  (The default constructor
  /// builds a class hierarchy from the symbol table.)
  explicit uncaught_exceptions_analysist(
    const class_hierarchyt &class_hierarchy);

  void collect_uncaught_exceptions(
    const goto_functionst &,
    const namespacet &);

  void output(const goto_functionst &) const;

  void operator()(
    const goto_functionst &,
    const namespacet &,
    exceptions_mapt &);

  friend class uncaught_exceptions_domaint;

 private:
  uncaught_exceptions_domaint domain;
  exceptions_mapt exceptions_map;

  /// the class hierarchy to use instead of the domain's, if set
  const class_hierarchyt *java_class_hierarchy = nullptr;
};

/// Apply the analysis to the Java goto program \p goto_functions, storing
/// in \p exceptions_map the exceptions that may leave each function with a
/// body.  The class hierarchy is built from the symbol table of \p ns.
void uncaught_exceptions(
  const goto_functionst &goto_functions,
  const namespacet &ns,
  std::map<irep_idt, std::set<irep_idt>> &exceptions_map);

/// Apply the analysis to the Java goto program \p goto_functions, storing
/// in \p exceptions_map the exceptions that may leave each function with a
/// body, and deciding with \p class_hierarchy, that of the instanceof checks
/// of the exception lowering, which handlers catch an exception.
void uncaught_exceptions(
  const goto_functionst &goto_functions,
  const namespacet &ns,
  const class_hierarchyt &class_hierarchy,
  std::map<irep_idt, std::set<irep_idt>> &exceptions_map);

#endif
