/*******************************************************************\

Module: A minimalistic BDD library, following Bryant's original paper
        and Andersen's lecture notes

Author: Daniel Kroening, kroening@kroening.com

\*******************************************************************/

/// \file
/// A minimalistic BDD library, following Bryant's original paper and Andersen's
///   lecture notes

#include "miniBDD.h"

#include <util/invariant.h>

#include <iostream>

/// Combine \p value into the hash \p seed of the values so far: multiply
/// the seed by an odd constant, then add the next value. 0x9e3779b1
/// (2654435761) is the prime closest to 2^32 / phi, a common multiplier in
/// multiplicative hashing (Knuth, TAOCP vol. 3, section 6.4).
/// \return The combined hash
static std::size_t combine_hash(std::size_t seed, unsigned value)
{
  return seed * 0x9e3779b1 + value;
}

void mini_bdd_nodet::remove_reference()
{
  PRECONDITION_WITH_DIAGNOSTICS(
    reference_counter != 0, "all references were already removed");

  reference_counter--;

  if(reference_counter == 0 && node_number >= 2)
  {
    mini_bdd_mgrt::reverse_keyt reverse_key(var, low, high);
    mgr->reverse_map.erase(reverse_key);
    low.clear();
    high.clear();
    mgr->free.push(this);
  }
}

mini_bddt mini_bdd_mgrt::Var(const std::string &label)
{
  var_table.push_back(var_table_entryt(label));
  true_bdd.node->var = var_table.size() + 1;
  false_bdd.node->var = var_table.size() + 1;
  return mk(var_table.size(), false_bdd, true_bdd);
}

void mini_bdd_mgrt::DumpDot(std::ostream &out, bool suppress_zero) const
{
  out << "digraph BDD {\n";

  out << "center = true;\n";

  out << "{ rank = same; { node [style=invis]; \"T\" };\n";

  if(!suppress_zero)
    out << "  { node [shape=box,fontsize=24]; \"0\"; }\n";

  out << "  { node [shape=box,fontsize=24]; \"1\"; }\n"
      << "}\n\n";

  for(unsigned v = 0; v < var_table.size(); v++)
  {
    out << "{ rank=same; "
           "{ node [shape=plaintext,fontname=\"Times Italic\",fontsize=24] \" "
        << var_table[v].label << " \" }; ";

    for(const auto &u : nodes)
    {
      if(u.var == (v + 1) && u.reference_counter != 0)
        out << '"' << u.node_number << "\"; ";
    }

    out << "}\n";
  }

  out << '\n';

  out << "{ edge [style = invis];";

  for(unsigned v = 0; v < var_table.size(); v++)
    out << " \" " << var_table[v].label << " \" ->";

  out << " \"T\"; }\n";

  out << '\n';

  for(const auto &u : nodes)
  {
    if(u.reference_counter == 0)
      continue;
    if(u.node_number <= 1)
      continue;

    if(!suppress_zero || u.high.node_number() != 0)
      out << '"' << u.node_number << '"' << " -> " << '"'
          << u.high.node_number() << '"'
          << " [style=solid,arrowsize=\".75\"];\n";

    if(!suppress_zero || u.low.node_number() != 0)
      out << '"' << u.node_number << '"' << " -> " << '"' << u.low.node_number()
          << '"' << " [style=dashed,arrowsize=\".75\"];\n";

    out << '\n';
  }

  out << "}\n";
}

void mini_bdd_mgrt::DumpTikZ(
  std::ostream &out,
  bool suppress_zero,
  bool node_numbers) const
{
  out << "\\begin{tikzpicture}[node distance=1cm]\n";

  out << "  \\tikzstyle{BDDnode}=[circle,draw=black,"
         "inner sep=0pt,minimum size=5mm]\n";

  for(unsigned v = 0; v < var_table.size(); v++)
  {
    out << "  \\node[";

    if(v != 0)
      out << "below of=v" << var_table[v - 1].label;

    out << "] (v" << var_table[v].label << ") {$\\mathit{" << var_table[v].label
        << "}$};\n";

    unsigned previous = 0;

    for(const auto &u : nodes)
    {
      if(u.var == (v + 1) && u.reference_counter != 0)
      {
        out << "  \\node[xshift=0cm, BDDnode, ";

        if(previous == 0)
          out << "right of=v" << var_table[v].label;
        else
          out << "right of=n" << previous;

        out << "] (n" << u.node_number << ") {";
        if(node_numbers)
          out << "\\small $" << u.node_number << "$";
        out << "};\n";
        previous = u.node_number;
      }
    }

    out << '\n';
  }

  out << '\n';

  out << "  % terminals\n";
  out << "  \\node[draw=black, style=rectangle, below of=v"
      << var_table.back().label << ", xshift=1cm] (n1) {$1$};\n";

  if(!suppress_zero)
    out << "  \\node[draw=black, style=rectangle, left of=n1] (n0) {$0$};\n";

  out << '\n';

  out << "  % edges\n";
  out << '\n';

  for(const auto &u : nodes)
  {
    if(u.reference_counter != 0 && u.node_number >= 2)
    {
      if(!suppress_zero || u.low.node_number() != 0)
        out << "  \\draw[->,dashed] (n" << u.node_number << ") -> (n"
            << u.low.node_number() << ");\n";

      if(!suppress_zero || u.high.node_number() != 0)
        out << "  \\draw[->] (n" << u.node_number << ") -> (n"
            << u.high.node_number() << ");\n";
    }
  }

  out << '\n';

  out << "\\end{tikzpicture}\n";
}

class mini_bdd_applyt
{
public:
  inline explicit mini_bdd_applyt(bool (*_fkt)(bool, bool)) : fkt(_fkt)
  {
  }

  mini_bddt operator()(const mini_bddt &x, const mini_bddt &y)
  {
    return APP_non_rec(x, y);
  }

protected:
  bool (*fkt)(bool, bool);
  mini_bddt APP_rec(const mini_bddt &x, const mini_bddt &y);
  mini_bddt APP_non_rec(const mini_bddt &x, const mini_bddt &y);

  /// Hash of a pair of node numbers, the key of the computed table
  struct node_pair_hasht
  {
    std::size_t operator()(const std::pair<unsigned, unsigned> &key) const
    {
      return combine_hash(key.first, key.second);
    }
  };

  // Computed table: the result for each pair of node numbers. It is
  // consulted at every step, so it is a hash table rather than a tree.
  typedef std::
    unordered_map<std::pair<unsigned, unsigned>, mini_bddt, node_pair_hasht>
      Gt;
  Gt G;
};

bool and_fkt(bool, bool);
bool or_fkt(bool, bool);
bool xor_fkt(bool, bool);
bool equal_fkt(bool, bool);

// Cases whose result is an argument or a constant. operator() runs
// APP_non_rec; APP_rec is the unused recursive form, so both check these
// before the general recursion. Negation is xor with true and is not one
// of these cases.
static bool apply_terminal(
  bool (*op)(bool, bool),
  const mini_bddt &x,
  const mini_bddt &y,
  mini_bddt &result)
{
  mini_bdd_mgrt *mgr = x.node->mgr;

  if(x.node == y.node)
  {
    if(op == and_fkt || op == or_fkt)
      result = x;
    else if(op == xor_fkt)
      result = mgr->False();
    else if(op == equal_fkt)
      result = mgr->True();
    else
      return false;
    return true;
  }

  if(op == and_fkt)
  {
    if(x.is_false() || y.is_false())
      result = mgr->False();
    else if(x.is_true())
      result = y;
    else if(y.is_true())
      result = x;
    else
      return false;
    return true;
  }

  if(op == or_fkt)
  {
    if(x.is_true() || y.is_true())
      result = mgr->True();
    else if(x.is_false())
      result = y;
    else if(y.is_false())
      result = x;
    else
      return false;
    return true;
  }

  // xor with false is the other argument. xor with true is negation,
  // which still walks the diagram.
  if(op == xor_fkt)
  {
    if(x.is_false())
      result = y;
    else if(y.is_false())
      result = x;
    else
      return false;
    return true;
  }

  return false;
}

mini_bddt mini_bdd_applyt::APP_rec(const mini_bddt &x, const mini_bddt &y)
{
  PRECONDITION_WITH_DIAGNOSTICS(
    x.is_initialized() && y.is_initialized(),
    "apply can only be called on initialized BDDs");
  PRECONDITION_WITH_DIAGNOSTICS(
    x.node->mgr == y.node->mgr,
    "apply can only be called on BDDs with the same manager");

  mini_bddt terminal;
  if(apply_terminal(fkt, x, y, terminal))
    return terminal;

  // dynamic programming
  std::pair<unsigned, unsigned> key(x.node_number(), y.node_number());
  Gt::const_iterator G_it = G.find(key);
  if(G_it != G.end())
    return G_it->second;

  mini_bdd_mgrt *mgr = x.node->mgr;

  mini_bddt u;

  if(x.is_constant() && y.is_constant())
    u = mini_bddt(fkt(x.is_true(), y.is_true()) ? mgr->True() : mgr->False());
  else if(x.var() == y.var())
    u =
      mgr->mk(x.var(), APP_rec(x.low(), y.low()), APP_rec(x.high(), y.high()));
  else if(x.var() < y.var())
    u = mgr->mk(x.var(), APP_rec(x.low(), y), APP_rec(x.high(), y));
  else /* x.var() > y.var() */
    u = mgr->mk(y.var(), APP_rec(x, y.low()), APP_rec(x, y.high()));

  G[key] = u;

  return u;
}

mini_bddt mini_bdd_applyt::APP_non_rec(const mini_bddt &_x, const mini_bddt &_y)
{
  struct stack_elementt
  {
    stack_elementt(mini_bddt &_result, const mini_bddt &_x, const mini_bddt &_y)
      : result(_result),
        x(_x),
        y(_y),
        key(x.node_number(), y.node_number()),
        var(0),
        phase(phaset::INIT)
    {
    }
    mini_bddt &result, x, y, lr, hr;
    std::pair<unsigned, unsigned> key;
    unsigned var;
    enum class phaset
    {
      INIT,
      FINISH
    } phase;
  };

  mini_bddt u; // return value

  std::stack<stack_elementt> stack;
  stack.push(stack_elementt(u, _x, _y));

  while(!stack.empty())
  {
    auto &t = stack.top();
    const mini_bddt &x = t.x;
    const mini_bddt &y = t.y;

    INVARIANT(
      x.is_initialized() && y.is_initialized(),
      "apply can only be called on initialized BDDs");
    INVARIANT(
      x.node->mgr == y.node->mgr,
      "apply can only be called on BDDs with the same manager");

    switch(t.phase)
    {
    case stack_elementt::phaset::INIT:
    {
      if(apply_terminal(fkt, x, y, t.result))
      {
        stack.pop();
        break;
      }

      // dynamic programming
      Gt::const_iterator G_it = G.find(t.key);
      if(G_it != G.end())
      {
        t.result = G_it->second;
        stack.pop();
      }
      else
      {
        if(x.is_constant() && y.is_constant())
        {
          bool result_truth = fkt(x.is_true(), y.is_true());
          const mini_bdd_mgrt &mgr = *x.node->mgr;
          t.result = result_truth ? mgr.True() : mgr.False();
          stack.pop();
        }
        else if(x.var() == y.var())
        {
          t.var = x.var();
          t.phase = stack_elementt::phaset::FINISH;

          INVARIANT(
            x.low().var() > t.var, "applying won't break variable order");
          INVARIANT(
            y.low().var() > t.var, "applying won't break variable order");
          INVARIANT(
            x.high().var() > t.var, "applying won't break variable order");
          INVARIANT(
            y.high().var() > t.var, "applying won't break variable order");

          stack.push(stack_elementt(t.lr, x.low(), y.low()));
          stack.push(stack_elementt(t.hr, x.high(), y.high()));
        }
        else if(x.var() < y.var())
        {
          t.var = x.var();
          t.phase = stack_elementt::phaset::FINISH;

          INVARIANT(
            x.low().var() > t.var, "applying won't break variable order");
          INVARIANT(
            x.high().var() > t.var, "applying won't break variable order");

          stack.push(stack_elementt(t.lr, x.low(), y));
          stack.push(stack_elementt(t.hr, x.high(), y));
        }
        else /* x.var() > y.var() */
        {
          t.var = y.var();
          t.phase = stack_elementt::phaset::FINISH;

          INVARIANT(
            y.low().var() > t.var, "applying won't break variable order");
          INVARIANT(
            y.high().var() > t.var, "applying won't break variable order");

          stack.push(stack_elementt(t.lr, x, y.low()));
          stack.push(stack_elementt(t.hr, x, y.high()));
        }
      }
    }
    break;

    case stack_elementt::phaset::FINISH:
    {
      mini_bdd_mgrt *mgr = x.node->mgr;
      t.result = mgr->mk(t.var, t.lr, t.hr);
      G[t.key] = t.result;
      stack.pop();
    }
    break;
    }
  }

  POSTCONDITION_WITH_DIAGNOSTICS(
    u.is_initialized(), "the resulting BDD is initialized");

  return u;
}

bool equal_fkt(bool x, bool y)
{
  return x == y;
}

mini_bddt mini_bddt::operator==(const mini_bddt &other) const
{
  return mini_bdd_applyt(equal_fkt)(*this, other);
}

bool xor_fkt(bool x, bool y)
{
  return x ^ y;
}

mini_bddt mini_bddt::operator^(const mini_bddt &other) const
{
  return mini_bdd_applyt(xor_fkt)(*this, other);
}

mini_bddt mini_bddt::operator!() const
{
  PRECONDITION_WITH_DIAGNOSTICS(
    is_initialized(), "BDD has to be initialized for negation");
  return node->mgr->True() ^ *this;
}

bool and_fkt(bool x, bool y)
{
  return x && y;
}

mini_bddt mini_bddt::operator&(const mini_bddt &other) const
{
  return mini_bdd_applyt(and_fkt)(*this, other);
}

bool or_fkt(bool x, bool y)
{
  return x || y;
}

mini_bddt mini_bddt::operator|(const mini_bddt &other) const
{
  return mini_bdd_applyt(or_fkt)(*this, other);
}

mini_bdd_mgrt::mini_bdd_mgrt()
{
  // add true/false nodes
  nodes.push_back(mini_bdd_nodet(this, 0, 0, mini_bddt(), mini_bddt()));
  false_bdd = mini_bddt(&nodes.back());
  nodes.push_back(mini_bdd_nodet(this, 1, 1, mini_bddt(), mini_bddt()));
  true_bdd = mini_bddt(&nodes.back());
}

mini_bdd_mgrt::~mini_bdd_mgrt()
{
}

mini_bddt
mini_bdd_mgrt::mk(unsigned var, const mini_bddt &low, const mini_bddt &high)
{
  PRECONDITION_WITH_DIAGNOSTICS(
    var <= var_table.size(), "cannot make a BDD for an unknown variable");
  PRECONDITION_WITH_DIAGNOSTICS(
    low.var() > var, "low-edge would break variable ordering");
  // NOLINTNEXTLINE(build/deprecated)
  PRECONDITION_WITH_DIAGNOSTICS(
    high.var() > var, "high-edge would break variable ordering");

  if(low.node_number() == high.node_number())
    return low;
  else
  {
    reverse_keyt reverse_key(var, low, high);
    reverse_mapt::const_iterator it = reverse_map.find(reverse_key);

    if(it != reverse_map.end())
      return mini_bddt(it->second);
    else
    {
      mini_bdd_nodet *n;

      if(free.empty())
      {
        unsigned new_number = nodes.back().node_number + 1;
        nodes.push_back(mini_bdd_nodet(this, var, new_number, low, high));
        n = &nodes.back();
      }
      else // reuse a node
      {
        n = free.top();
        free.pop();
        n->var = var;
        n->low = low;
        n->high = high;
      }

      reverse_map[reverse_key] = n;
      return mini_bddt(n);
    }
  }
}

bool mini_bdd_mgrt::reverse_keyt::operator==(
  const mini_bdd_mgrt::reverse_keyt &y) const
{
  return var == y.var && low == y.low && high == y.high;
}

std::size_t mini_bdd_mgrt::reverse_key_hasht::operator()(
  const mini_bdd_mgrt::reverse_keyt &key) const
{
  return combine_hash(combine_hash(key.var, key.low), key.high);
}

void mini_bdd_mgrt::DumpTable(std::ostream &out) const
{
  out << "\\# & \\mathit{var} & \\mathit{low} &"
         " \\mathit{high} \\\\\\hline\n";

  for(const auto &n : nodes)
  {
    out << n.node_number << " & ";

    if(n.node_number == 0 || n.node_number == 1)
      out << n.var << " & & \\\\";
    else if(n.reference_counter == 0)
      out << "- & - & - \\\\";
    else
      out << n.var << "\\," << var_table[n.var - 1].label << " & "
          << n.low.node_number() << " & " << n.high.node_number() << " \\\\";

    if(n.node_number == 1)
      out << "\\hline";

    out << " % " << n.reference_counter << '\n';
  }
}

class restrictt
{
public:
  inline restrictt(const unsigned _var, const bool _value)
    : var(_var), value(_value)
  {
  }

  mini_bddt operator()(const mini_bddt &u)
  {
    return RES(u);
  }

protected:
  const unsigned var;
  const bool value;

  mini_bddt RES(const mini_bddt &u);

  // Memoisation (a.k.a. computed table): a BDD is a DAG whose sub-graphs
  // are shared, so a plain recursion revisits shared sub-graphs
  // repeatedly, which is exponential in the worst case. We cache results
  // keyed on the node number. 'var' and 'value' are fixed for a given
  // restrictt instance, hence need not be part of the key. Node numbers
  // are stable keys for as long as the root passed to operator() stays
  // referenced: every key is a node reachable from that root, so none of
  // them can be freed and recycled by remove_reference(). Hence, use a
  // restrictt instance for a single root only (as restrict() does).
  typedef std::map<unsigned, mini_bddt> Gt;
  Gt G;
};

mini_bddt restrictt::RES(const mini_bddt &u)
{
  // replace 'var' in 'u' by constant 'value'

  PRECONDITION_WITH_DIAGNOSTICS(
    u.is_initialized(),
    "restricting variables can only be done in initialized BDDs");
  mini_bdd_mgrt *mgr = u.node->mgr;

  // dynamic programming
  const unsigned key = u.node_number();
  Gt::const_iterator G_it = G.find(key);
  if(G_it != G.end())
    return G_it->second;

  mini_bddt t;

  if(u.var() > var)
    t = u;
  else if(u.var() < var)
    t = mgr->mk(u.var(), RES(u.low()), RES(u.high()));
  else // u.var()==var
    t = RES(value ? u.high() : u.low());

  G[key] = t;

  return t;
}

mini_bddt restrict(const mini_bddt &u, unsigned var, const bool value)
{
  return restrictt(var, value)(u);
}

mini_bddt exists(const mini_bddt &u, const unsigned var)
{
  // u[var/0] OR u[var/1]
  return restrict(u, var, false) | restrict(u, var, true);
}

mini_bddt substitute(const mini_bddt &t, unsigned var, const mini_bddt &tp)
{
  // t[var/tp] =
  //  ( tp &t[var/1]) |
  //  (!tp &t[var/0])

  return (tp & restrict(t, var, true)) | ((!tp) & restrict(t, var, false));
}

void cubes(const mini_bddt &u, const std::string &path, std::string &result)
{
  if(u.is_false())
    return;
  else if(u.is_true())
  {
    result += path;
    result += '\n';
    return;
  }

  mini_bdd_mgrt *mgr = u.node->mgr;
  std::string path_low = path;
  std::string path_high = path;
  if(!path.empty())
  {
    path_low += " & ";
    path_high += " & ";
  }
  path_low += '!' + mgr->var_table[u.var() - 1].label;
  path_high += mgr->var_table[u.var() - 1].label;
  cubes(u.low(), path_low, result);
  cubes(u.high(), path_high, result);
}

std::string cubes(const mini_bddt &u)
{
  if(u.is_false())
    return "false\n";
  else if(u.is_true())
    return "true\n";
  else
  {
    std::string result;
    cubes(u, "", result);
    return result;
  }
}

bool OneSat(const mini_bddt &v, std::map<unsigned, bool> &assignment)
{
  // http://www.ecs.umass.edu/ece/labs/vlsicad/ece667/reading/somenzi99bdd.pdf
  if(v.is_true())
    return true;
  else if(v.is_false())
    return false;
  else
  {
    assignment[v.var()] = true;
    if(OneSat(v.high(), assignment))
      return true;
    assignment[v.var()] = false;
    return OneSat(v.low(), assignment);
  }
}
