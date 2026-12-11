/*******************************************************************\

Module: Detection for Uninitialized Local Variables

Author: Daniel Kroening

Date: January 2010

\*******************************************************************/

/// \file
/// Detection for Uninitialized Local Variables

#include "uninitialized.h"

#include <util/pointer_expr.h>
#include <util/std_expr.h>

#include <analyses/uninitialized_domain.h>

#include <algorithm>

class uninitializedt
{
public:
  explicit uninitializedt(symbol_table_baset &_symbol_table)
    : symbol_table(_symbol_table), ns(_symbol_table)
  {
  }

  void add_assertions(
    const irep_idt &function_identifer,
    goto_programt &goto_program);

protected:
  symbol_table_baset &symbol_table;
  namespacet ns;
  uninitialized_analysist uninitialized_analysis;

  // The parts of variables (see uninitialized_cells) that need tracking,
  // i.e., are uninitialized and may be read?
  std::set<irep_idt> tracking;

  void get_tracking(goto_programt::const_targett i_it);

  std::vector<irep_idt> cells_accessed(const exprt &access) const;
  std::vector<std::vector<irep_idt>>
  cells_read(const goto_programt::instructiont &instruction) const;
};

/// The accesses to variables in \p src that read them: symbols, and
/// members of symbols.  The objects that are pointed to are not included.
static void accesses_read(const exprt &src, std::list<exprt> &dest)
{
  if(src.id() == ID_symbol)
    dest.push_back(src);
  else if(
    src.id() == ID_member && to_member_expr(src).struct_op().id() == ID_symbol)
  {
    dest.push_back(src);
  }
  else if(src.id() == ID_address_of)
  {
    // don't traverse!
  }
  else if(src.id() == ID_dereference)
    accesses_read(to_dereference_expr(src).pointer(), dest);
  else
  {
    for(const auto &op : src.operands())
      accesses_read(op, dest);
  }
}

/// The parts of a variable that \p access reads or writes: the component of
/// a struct variable if it is limited to one, and all parts otherwise.
/// \return the parts, or an empty vector if \p access is not an access to a
///   variable
std::vector<irep_idt> uninitializedt::cells_accessed(const exprt &access) const
{
  const auto root = uninitialized_access(access);
  const symbolt *symbol;
  if(!root.has_value() || ns.lookup(root->first, symbol))
    return {};

  std::vector<irep_idt> cells = uninitialized_cells(*symbol, ns);

  if(!root->second.empty())
  {
    const irep_idt cell =
      id2string(root->first) + "." + id2string(root->second);
    if(std::find(cells.begin(), cells.end(), cell) != cells.end())
      return {cell};
  }

  return cells;
}

/// For each read access in \p instruction, the parts of the variable that it
/// reads.
std::vector<std::vector<irep_idt>>
uninitializedt::cells_read(const goto_programt::instructiont &instruction) const
{
  std::list<exprt> accesses;
  for(const auto &expr : expressions_read(instruction))
    accesses_read(expr, accesses);

  std::vector<std::vector<irep_idt>> result;
  for(const auto &access : accesses)
  {
    auto cells = cells_accessed(access);
    if(!cells.empty())
      result.push_back(std::move(cells));
  }

  return result;
}

/// Determine which parts of variables need tracking, i.e., are
/// uninitialized and may be read.  A read of a whole struct variable is
/// reported only when none of its components is known to be initialized: a
/// struct with some initialized components may be copied.
void uninitializedt::get_tracking(goto_programt::const_targett i_it)
{
  const std::set<irep_idt> &uninitialized =
    uninitialized_analysis[i_it].uninitialized;

  for(const auto &cells : cells_read(*i_it))
  {
    if(std::all_of(
         cells.begin(),
         cells.end(),
         [&uninitialized](const irep_idt &cell)
         { return uninitialized.find(cell) != uninitialized.end(); }))
    {
      tracking.insert(cells.begin(), cells.end());
    }
  }
}

void uninitializedt::add_assertions(
  const irep_idt &function_identifier,
  goto_programt &goto_program)
{
  uninitialized_analysis(function_identifier, goto_program, ns);

  // find out which variables need tracking

  tracking.clear();
  forall_goto_program_instructions(i_it, goto_program)
    get_tracking(i_it);

  // add tracking symbols to symbol table
  for(const auto &cell : tracking)
  {
    const std::string &cell_name = id2string(cell);
    const std::size_t dot = cell_name.find('.');
    const symbolt &symbol =
      ns.lookup(dot == std::string::npos ? cell : cell_name.substr(0, dot));

    symbolt new_symbol{cell_name + "#initialized", bool_typet(), symbol.mode};
    new_symbol.base_name =
      id2string(symbol.base_name) +
      (dot == std::string::npos ? "" : cell_name.substr(dot)) + "#initialized";
    new_symbol.location=symbol.location;
    new_symbol.module=symbol.module;
    new_symbol.is_thread_local=true;
    new_symbol.is_file_local=true;
    new_symbol.is_lvalue=true;

    symbol_table.insert(std::move(new_symbol));
  }

  Forall_goto_program_instructions(i_it, goto_program)
  {
    goto_programt::instructiont &instruction=*i_it;

    if(instruction.is_decl())
    {
      // if we track it, add declaration and assignment
      // for tracking variable!

      const symbolt *symbol;
      if(ns.lookup(instruction.decl_symbol().identifier(), symbol))
        continue;

      const source_locationt source_location = instruction.source_location();

      for(const auto &cell : uninitialized_cells(*symbol, ns))
      {
        if(tracking.find(cell) == tracking.end())
          continue;

        symbol_exprt symbol_expr(
          id2string(cell) + "#initialized", bool_typet());
        goto_programt::instructiont i1 =
          goto_programt::make_decl(symbol_expr, source_location);

        goto_programt::instructiont i2 = goto_programt::make_assignment(
          symbol_expr, false_exprt(), source_location);

        goto_programt::targett i1_it =
          goto_program.insert_after(i_it, std::move(i1));
        goto_program.insert_after(i1_it, std::move(i2));
        i_it++, i_it++;
      }
    }
    else
    {
      const std::set<irep_idt> &uninitialized=
        uninitialized_analysis[i_it].uninitialized;

      // the instruction is moved when inserting before it
      const std::vector<std::vector<irep_idt>> read = cells_read(instruction);
      std::list<exprt> written = expressions_written(instruction);

      // a variable whose address is taken may be initialized through the
      // pointer, e.g., by a function that the address is passed to
      for(const auto &expr : expressions_read(instruction))
      {
        expr.visit_pre(
          [&written](const exprt &e)
          {
            if(e.id() == ID_address_of)
              written.push_back(to_address_of_expr(e).object());
          });
      }

      // check tracking variables
      for(const auto &cells : read)
      {
        if(!std::all_of(
             cells.begin(),
             cells.end(),
             [&uninitialized](const irep_idt &cell)
             { return uninitialized.find(cell) != uninitialized.end(); }))
        {
          continue;
        }

        exprt::operandst flags;
        for(const auto &cell : cells)
        {
          INVARIANT(tracking.find(cell) != tracking.end(), "not tracked");
          flags.push_back(
            symbol_exprt(id2string(cell) + "#initialized", bool_typet()));
        }

        // a whole struct is named by its identifier, a component by its cell
        const std::string name =
          cells.size() == 1 ? id2string(cells.front())
                            : id2string(cells.front())
                                .substr(0, id2string(cells.front()).find('.'));

        // insert assertion
        source_locationt annotated_location = instruction.source_location();
        annotated_location.set_comment(
          "use of uninitialized local variable " + name);
        annotated_location.set_property_class("uninitialized local");
        goto_programt::instructiont assertion =
          goto_programt::make_assertion(disjunction(flags), annotated_location);

        goto_program.insert_before_swap(i_it, assertion);
        i_it++;
      }

      // set tracking variables
      for(const auto &lhs : written)
      {
        for(const auto &cell : cells_accessed(lhs))
        {
          if(tracking.find(cell) == tracking.end())
            continue;

          goto_programt::instructiont assignment =
            goto_programt::make_assignment(
              symbol_exprt(id2string(cell) + "#initialized", bool_typet()),
              true_exprt(),
              instruction.source_location());

          goto_program.insert_before_swap(i_it, assignment);
          i_it++;
        }
      }
    }
  }
}

void add_uninitialized_locals_assertions(goto_modelt &goto_model)
{
  for(auto &gf_entry : goto_model.goto_functions.function_map)
  {
    uninitializedt uninitialized(goto_model.symbol_table);

    uninitialized.add_assertions(gf_entry.first, gf_entry.second.body);
  }
}

void show_uninitialized(
  const goto_modelt &goto_model,
  std::ostream &out)
{
  const namespacet ns(goto_model.symbol_table);

  for(const auto &gf_entry : goto_model.goto_functions.function_map)
  {
    if(gf_entry.second.body_available())
    {
      out << "////\n";
      out << "//// Function: " << gf_entry.first << '\n';
      out << "////\n\n";
      uninitialized_analysist uninitialized_analysis;
      uninitialized_analysis(gf_entry.first, gf_entry.second.body, ns);
      uninitialized_analysis.output(
        ns, gf_entry.first, gf_entry.second.body, out);
    }
  }
}
