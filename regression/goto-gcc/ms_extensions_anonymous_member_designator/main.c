// -fms-extensions: designated initializers name members of an anonymous
// member of tagged struct or union type, as member access does. The shapes
// are those of the Linux kernel's struct ns_common (which embeds struct
// ns_tree) and socket_lock_t (struct slock_owned inside an anonymous union).
// The members have pairwise incompatible types, and the initializers are
// objects of these types, so initializing a different member than the
// designated one is a type error.
struct a
{
  int v;
};
struct b
{
  int v;
};
struct c
{
  int v;
};

struct tree
{
  struct a id;
  struct b ref;
};

struct common
{
  struct
  {
    struct c count;
  };
  struct tree; // anonymous member of tagged type
  int last;
};

typedef struct
{
  union
  {
    struct owned
    {
      struct a owned;
      struct b lock;
    };
    long combined;
  };
  struct c other;
} lock_t;

struct common g = {.count = {1}, .ref = {3}, .id = {2}, .last = 4};

int main(void)
{
  struct a six = {6}, eight = {8};
  struct b five = {5};
  struct c seven = {7};
  lock_t l = {.lock = five, .owned = six, .other = seven};
  struct common s = {.id = eight, .count = seven};
  return g.id.v + g.ref.v + l.owned.v + l.lock.v + s.id.v;
}
