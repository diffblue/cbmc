// [over.match.oper]/3 + [over.match.best.general]/2.4: when a
// member function-template specialization and a non-template free
// function (e.g., a `friend` operator) are both viable for an
// overloaded operator, [over.match.best.general]/2.4 (paragraph 5/6) requires
// the non-template to win once their conversion sequences have the
// same rank.
//
// Member and non-member candidates form one candidate set: the first
// viable member candidate does not win by itself when a non-template free
// operator (e.g., a `friend` declared in the enclosing class) is also
// viable.
//
// The shape is that of CBMC's own `messaget`:
//
//   class messaget {
//   public:
//     class mstreamt : public std::ostringstream {
//       // non-template members
//       mstreamt &operator<<(const xmlt &)         { /* ... */ }
//       mstreamt &operator<<(const json_objectt &) { /* ... */ }
//       template <class T>
//       mstreamt &operator<<(const T &x) {         // template member
//         static_cast<std::ostream &>(*this) << x;
//         return *this;
//       }
//     };
//     class eomt {};
//     friend mstreamt &operator<<(mstreamt &, eomt); // non-template friend
//   };
//
// For `m << eom` (eom: messaget::eomt), the non-template friend
// must win.  Instantiating the member template instead would make its
// body's `static_cast<std::ostream &>(*this) << eomt` ill-formed (no
// operator<< for 'struct basic_ostream &' and 'const struct
// messaget::eomt').  Every translation unit that includes `<message.h>`
// contains such `m << eom` calls.

class messaget
{
public:
  class mstreamt
  {
  public:
    // Non-template member overload, so that the member candidates include
    // both a non-template and a template member (the latter is the only
    // viable member for eomt).
    struct other_t
    {
    };
    mstreamt &operator<<(const other_t &)
    {
      return *this;
    }

    // Template member overload — viable for any T including eomt.
    template <class T>
    mstreamt &operator<<(const T &x)
    {
      // Viable for eomt, but the non-template friend below must be
      // selected instead.
      return *this;
    }
  };

  class eomt
  {
  };

  // Non-template friend — must win over the member template.
  friend mstreamt &operator<<(mstreamt &m, eomt)
  {
    return m;
  }
};

int main()
{
  messaget::mstreamt m;
  messaget::eomt e;
  m << e;
  return 0;
}
