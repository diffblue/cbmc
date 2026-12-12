struct record
{
  int id;
  int flags;
  int values[2];
};

int main(int argc, char **argv)
{
  struct record a;
  a.id = argc;
  // a.flags was never assigned
  int sum = a.flags;
  // a.id was
  sum = a.id;

  struct record b;
  b.values[0] = 1;
  // an assignment to an element initializes the array component
  sum = b.values[1];
  // a copy of a struct with an initialized component is fine
  struct record c = b;

  struct record d;
  // a copy of a struct of which nothing is initialized is not
  struct record e = d;

  struct record f;
  f = a;
  // initialized by the assignment of the whole struct
  sum = f.flags;

  sum = c.id;
  sum = e.id;

  return sum;
}
