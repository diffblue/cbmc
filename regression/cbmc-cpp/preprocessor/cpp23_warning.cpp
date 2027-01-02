// C++23: #warning preprocessor directive
#warning "This is a test warning"

int main()
{
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
