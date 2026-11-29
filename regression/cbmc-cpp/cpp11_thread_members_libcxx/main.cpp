// libc++ defines std::thread's destructor, join and detach in its compiled
// library (src/thread.cpp); CBMC models them.
#include <thread>

void run(std::thread &t)
{
  t.join();
}

void leave(std::thread &t)
{
  t.detach();
}

int main()
{
  {
    // [thread.thread.destr]/1: a thread that is not joinable is destroyed
    std::thread t;
    __CPROVER_assert(!t.joinable(), "not joinable");
  }
  __CPROVER_assert(false, "WRONG (must FAIL)");
}
