// C11 6.7.9p2: an initializer shall not provide a value for an object
// not contained within the entity being initialized
struct P
{
  int x;
  int y;
};
struct P p = {1, 2, 3};
int main(void)
{
  return p.y;
}
