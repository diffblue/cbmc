/*******************************************************************\

Module: SMT2 Solver that uses boolbv and the default SAT solver

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

#include <util/message.h>
#include <util/namespace.h>
#include <util/simplify_expr.h>
#include <util/symbol_table.h>

#include <solvers/flattening/boolbv.h>
#include <solvers/sat/satcheck.h>

#include "smt2_format.h"
#include "smt2_parser.h"

#include <fstream> // IWYU pragma: keep
#include <iostream>

/// A `boolbvt` that records whether it replaced a term that it cannot
/// convert by unconstrained bits.
class smt2_boolbvt : public boolbvt
{
public:
  using boolbvt::boolbvt;

  /// Set once a term has been replaced by unconstrained bits. A satisfying
  /// assignment then need not satisfy the input. This stays set, as the
  /// conversion of the term is cached and later constraints may reuse it.
  bool terms_ignored = false;

protected:
  void ignoring(const exprt &expr) override
  {
    terms_ignored = true;
    boolbvt::ignoring(expr);
  }
};

class smt2_solvert:public smt2_parsert
{
public:
  smt2_solvert(std::istream &_in, smt2_boolbvt &_solver)
    : smt2_parsert(_in), solver(_solver), status(NOT_SOLVED)
  {
    setup_commands();
  }

protected:
  smt2_boolbvt &solver;

  void setup_commands();
  void define_constants();
  void expand_function_applications(exprt &);
  void report_result(decision_proceduret::resultt);

  std::set<irep_idt> constants_done;

  /// Set when the input asked for assertions to be retracted, which we do
  /// not support.
  bool assertions_may_be_stale = false;

  /// Set when an assertion failed with an error and was not, or only partly,
  /// added to the solver.
  bool assertions_dropped = false;

  enum
  {
    NOT_SOLVED,
    SAT,
    UNSAT
  } status;
};

void smt2_solvert::define_constants()
{
  for(const auto &id : id_map)
  {
    if(id.second.type.id() == ID_mathematical_function)
      continue;

    if(id.second.definition.is_nil())
      continue;

    const irep_idt &identifier = id.first;

    // already done?
    if(constants_done.find(identifier)!=constants_done.end())
      continue;

    constants_done.insert(identifier);

    exprt def = id.second.definition;
    expand_function_applications(def);
    solver.set_to_true(
      equal_exprt(symbol_exprt(identifier, id.second.type), def));
  }
}

/// Print the result of a satisfiability check and record it in `status`.
/// Reports "unknown" instead of "unsat" when assertions that should have
/// been retracted are still present, as the unsatisfiability may be due to
/// them. Reports "unknown" instead of "sat" when assertions were dropped or
/// terms were replaced by unconstrained bits, as the model then need not
/// satisfy the input. Dropping constraints only adds models, so "unsat"
/// remains valid in that case.
void smt2_solvert::report_result(decision_proceduret::resultt result)
{
  switch(result)
  {
  case decision_proceduret::resultt::D_SATISFIABLE:
    if(assertions_dropped || solver.terms_ignored)
    {
      std::cout << "unknown\n";
      status = NOT_SOLVED;
    }
    else
    {
      std::cout << "sat\n";
      status = SAT;
    }
    break;

  case decision_proceduret::resultt::D_UNSATISFIABLE:
    if(assertions_may_be_stale)
    {
      std::cout << "unknown\n";
      status = NOT_SOLVED;
    }
    else
    {
      std::cout << "unsat\n";
      status = UNSAT;
    }
    break;

  case decision_proceduret::resultt::D_ERROR:
    std::cout << "error\n";
    status = NOT_SOLVED;
  }
}

void smt2_solvert::expand_function_applications(exprt &expr)
{
  for(exprt &op : expr.operands())
    expand_function_applications(op);

  if(expr.id()==ID_function_application)
  {
    auto &app=to_function_application_expr(expr);

    if(app.function().id() == ID_symbol)
    {
      // look up the symbol
      auto identifier = to_symbol_expr(app.function()).identifier();
      auto f_it = id_map.find(identifier);

      if(f_it != id_map.end())
      {
        const auto &f = f_it->second;

        DATA_INVARIANT(
          f.type.id() == ID_mathematical_function,
          "type of function symbol must be mathematical_function_type");

        const auto &domain = to_mathematical_function_type(f.type).domain();

        DATA_INVARIANT(
          domain.size() == app.arguments().size(),
          "number of parameters must match number of arguments");

        // Does it have a definition? It's otherwise uninterpreted.
        if(!f.definition.is_nil())
        {
          exprt body = f.definition;

          if(body.id() == ID_lambda)
            body = to_lambda_expr(body).application(app.arguments());

          expand_function_applications(body); // rec. call
          expr = body;
        }
      }
    }
  }
}

void smt2_solvert::setup_commands()
{
  {
    commands["assert"] = [this]()
    {
      try
      {
        exprt e = expression();
        if(e.is_not_nil())
        {
          expand_function_applications(e);
          solver.set_to_true(e);
        }
      }
      catch(...)
      {
        // The caller reports the error and skips the rest of the command.
        assertions_dropped = true;
        throw;
      }
    };

    commands["check-sat"] = [this]() {
      // add constant definitions as constraints
      define_constants();

      report_result(solver());
    };

    commands["check-sat-assuming"] = [this]() {
      std::vector<exprt> assumptions;

      if(next_token() != smt2_tokenizert::OPEN)
        throw error("check-sat-assuming expects list as argument");

      while(smt2_tokenizer.peek() != smt2_tokenizert::CLOSE &&
            smt2_tokenizer.peek() != smt2_tokenizert::END_OF_FILE)
      {
        auto e = expression(); // any term
        expand_function_applications(e);
        assumptions.push_back(solver.handle(e));
      }

      if(next_token() != smt2_tokenizert::CLOSE)
        throw error("check-sat-assuming expects ')' at end of list");

      // add constant definitions as constraints
      define_constants();

      // add the assumptions
      solver.push(assumptions);

      report_result(solver());

      // remove the assumptions again
      solver.pop();
    };

    commands["display"] = [this]() {
      // this is a command that Z3 appears to implement
      exprt e = expression();
      if(e.is_not_nil())
        std::cout << smt2_format(e) << '\n';
    };

    commands["get-unsat-assumptions"] = [this]() {
      throw error("not yet implemented");
    };

    commands["get-value"] = [this]() {
      std::vector<exprt> ops;

      if(next_token() != smt2_tokenizert::OPEN)
        throw error("get-value expects list as argument");

      while(smt2_tokenizer.peek() != smt2_tokenizert::CLOSE &&
            smt2_tokenizer.peek() != smt2_tokenizert::END_OF_FILE)
      {
        ops.push_back(expression()); // any term
      }

      if(next_token() != smt2_tokenizert::CLOSE)
        throw error("get-value expects ')' at end of list");

      if(status != SAT)
        throw error("model is not available");

      std::vector<exprt> values;
      values.reserve(ops.size());

      for(const auto &op : ops)
      {
        if(op.id() != ID_symbol)
          throw error("get-value expects symbol");

        const auto &identifier = to_symbol_expr(op).identifier();

        const auto id_map_it = id_map.find(identifier);

        if(id_map_it == id_map.end())
          throw error() << "unexpected symbol '" << identifier << '\'';

        const exprt value = solver.get(op);

        if(value.is_nil())
          throw error() << "no value for '" << identifier << '\'';

        values.push_back(value);
      }

      std::cout << '(';

      for(std::size_t op_nr = 0; op_nr < ops.size(); op_nr++)
      {
        if(op_nr != 0)
          std::cout << "\n ";

        std::cout << '(' << smt2_format(ops[op_nr]) << ' '
                  << smt2_format(values[op_nr]) << ')';
      }

      std::cout << ")\n";
    };

    commands["echo"] = [this]()
    {
      auto str_token = next_token();
      if(str_token != smt2_tokenizert::STRING_LITERAL)
        throw error("expected string literal");

      std::cout << smt2_format(constant_exprt(str_token.text, string_typet()))
                << '\n';
    };

    commands["get-assignment"] = [this]() {
      // print satisfying assignment for all named expressions

      if(status != SAT)
        throw error("model is not available");

      bool first = true;

      std::cout << '(';
      for(const auto &named_term : named_terms)
      {
        const symbol_tablet symbol_table;
        const namespacet ns(symbol_table);
        const auto value =
          simplify_expr(solver.get(named_term.second.term), ns);

        if(value.is_constant())
        {
          if(first)
            first = false;
          else
            std::cout << '\n' << ' ';

          std::cout << '(' << smt2_format(named_term.second.name) << ' '
                    << smt2_format(value) << ')';
        }
      }
      std::cout << ')' << '\n';
    };

    commands["get-model"] = [this]() {
      // print a model for all identifiers

      if(status != SAT)
        throw error("model is not available");

      const symbol_tablet symbol_table;
      const namespacet ns(symbol_table);

      bool first = true;

      std::cout << '(';
      for(const auto &id : id_map)
      {
        const symbol_exprt name(id.first, id.second.type);
        const auto value = simplify_expr(solver.get(name), ns);

        if(value.is_not_nil())
        {
          if(first)
            first = false;
          else
            std::cout << '\n' << ' ';

          std::cout << "(define-fun " << smt2_format(name) << ' ';

          if(id.second.type.id() == ID_mathematical_function)
            throw error("models for functions unimplemented");
          else
            std::cout << "() " << smt2_format(id.second.type);

          std::cout << ' ' << smt2_format(value) << ')';
        }
      }
      std::cout << ')' << '\n';
    };

    commands["simplify"] = [this]() {
      // this is a command that Z3 appears to implement
      exprt e = expression();
      if(e.is_not_nil())
      {
        const symbol_tablet symbol_table;
        const namespacet ns(symbol_table);
        exprt e_simplified = simplify_expr(e, ns);
        std::cout << smt2_format(e_simplified) << '\n';
      }
    };
    // push, pop, reset and reset-assertions are not supported: we cannot
    // retract assertions. Report an error, and do not report "unsat" after
    // any assertions should have been retracted, as the unsatisfiability may
    // be caused by such an assertion. A "sat" answer remains valid, as any
    // model of a superset of the assertions is also a model of the subset.
    commands["push"] = [this]() { throw error("push is not supported"); };

    commands["pop"] = [this]()
    {
      assertions_may_be_stale = true;
      throw error("pop is not supported");
    };

    commands["reset"] = [this]()
    {
      assertions_may_be_stale = true;
      throw error("reset is not supported");
    };

    commands["reset-assertions"] = [this]()
    {
      assertions_may_be_stale = true;
      throw error("reset-assertions is not supported");
    };
  }

#if 0
    // TODO:
    | ( declare-const hsymboli hsorti )
    | ( declare-datatype hsymboli hdatatype_deci)
    | ( declare-datatypes ( hsort_deci n+1 ) ( hdatatype_deci n+1 ) )
    | ( declare-fun hsymboli ( hsorti ??? ) hsorti )
    | ( declare-sort hsymboli hnumerali )
    | ( define-fun hfunction_def i )
    | ( define-fun-rec hfunction_def i )
    | ( define-funs-rec ( hfunction_deci n+1 ) ( htermi n+1 ) )
    | ( define-sort hsymboli ( hsymboli ??? ) hsorti )
    | ( get-assertions )
    | ( get-info hinfo_flag i )
    | ( get-option hkeywordi )
    | ( get-proof )
    | ( get-unsat-assumptions )
    | ( get-unsat-core )
    | ( pop hnumerali )
    | ( push hnumerali )
    | ( reset )
    | ( reset-assertions )
    | ( set-info hattributei )
    | ( set-option hoptioni )
#endif
}

class smt2_message_handlert : public message_handlert
{
public:
  void print(unsigned level, const std::string &message) override
  {
    message_handlert::print(level, message);

    if(level < 4) // errors
      std::cout << "(error \"" << message << "\")\n";
    else
      std::cout << "; " << message << '\n';
  }

  void print(unsigned, const xmlt &) override
  {
  }

  void print(unsigned, const jsont &) override
  {
  }

  void flush(unsigned) override
  {
    std::cout << std::flush;
  }
};

int solver(std::istream &in)
{
  symbol_tablet symbol_table;
  namespacet ns(symbol_table);

  smt2_message_handlert message_handler;
  messaget message(message_handler);

  // this is our default verbosity
  message_handler.set_verbosity(messaget::M_STATISTICS);

  satcheckt satcheck{message_handler};
  smt2_boolbvt boolbv{ns, satcheck, message_handler};

  smt2_solvert smt2_solver{in, boolbv};
  bool error_found = false;

  while(!smt2_solver.exit)
  {
    try
    {
      smt2_solver.parse();
    }
    catch(const smt2_tokenizert::smt2_errort &error)
    {
      smt2_solver.skip_to_end_of_list();
      error_found = true;
      message.error().source_location.set_line(error.get_line_no());
      message.error() << error.what() << messaget::eom;
    }
    catch(const analysis_exceptiont &error)
    {
      smt2_solver.skip_to_end_of_list();
      error_found = true;
      message.error() << error.what() << messaget::eom;
    }
  }

  if(error_found)
    return 20;
  else
    return 0;
}

int main(int argc, const char *argv[])
{
  if(argc==1)
    return solver(std::cin);

  if(argc!=2)
  {
    std::cerr << "usage: smt2_solver file\n";
    return 1;
  }

  std::ifstream in(argv[1]);
  if(!in)
  {
    std::cerr << "failed to open " << argv[1] << '\n';
    return 1;
  }

  return solver(in);
}
