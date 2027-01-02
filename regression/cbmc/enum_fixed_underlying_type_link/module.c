enum flags : long long;
typedef enum flags flags_t;

flags_t current;
struct holder
{
  flags_t f;
};

void set_current(flags_t f)
{
  current = f;
}

flags_t get(const struct holder *h)
{
  return h->f;
}
