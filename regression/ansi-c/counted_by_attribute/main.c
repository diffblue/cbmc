// The counted_by attribute in the places GCC 15 accepts it, and the type of
// __builtin_counted_by_ref.
enum e
{
  E0
};

struct after
{
  long n;
  char arr[] __attribute__((counted_by(n)));
};

struct before
{
  int n;
  __attribute__((__counted_by__(n))) char arr[];
};

struct anonymous_counter
{
  struct
  {
    short n;
  };
  int arr[] __attribute__((counted_by(n)));
};

struct bit_field_counter
{
  unsigned n : 4;
  char arr[] __attribute__((counted_by(n)));
};

struct enum_counter
{
  enum e n;
  char arr[] __attribute__((counted_by(n)));
};

struct none
{
  int n;
  char fixed[4];
  char arr[];
};

#define COUNTER_TYPE(s, m, t)                                                  \
  _Static_assert(                                                              \
    __builtin_types_compatible_p(                                              \
      typeof(__builtin_counted_by_ref(((struct s *)0)->m)), t),                \
    #s)

COUNTER_TYPE(after, arr, long *);
COUNTER_TYPE(before, arr, int *);
COUNTER_TYPE(anonymous_counter, arr, short *);
COUNTER_TYPE(enum_counter, arr, enum e *);
COUNTER_TYPE(none, arr, void *);
COUNTER_TYPE(none, fixed, void *);

int main(void)
{
  return 0;
}
