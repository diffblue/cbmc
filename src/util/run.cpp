/*******************************************************************\

Module:

Author: Daniel Kroening

Date: August 2012

\*******************************************************************/

#include "run.h"

#ifdef _WIN32
// clang-format off
#include <util/pragma_push.def>
#ifdef _MSC_VER
#pragma warning(disable:4668)
  // using #if/#elif on undefined macro
#pragma warning(disable:5039)
// pointer or reference to potentially throwing function passed to extern C
#endif
#include <process.h>
#include <windows.h>
#include <util/pragma_pop.def>
#include "tempfile.h"
#include "unicode.h"
// clang-format on
#else

#  include <sys/wait.h>

#  include <cctype>
#  include <cerrno>
#  include <cstdio>
#  include <cstdlib>
#  include <cstring>
#  include <fcntl.h>
#  include <signal.h>
#  include <spawn.h>
#  include <unistd.h>
// POSIX defines S_IRUSR and S_IWUSR in sys/stat.h. glibc's fcntl.h also
// defines them, so include-what-you-use, which runs with glibc, would ask to
// remove this include.
#  ifndef __GLIBC__
#    include <sys/stat.h>
#  endif

#  ifdef __APPLE__
#    include <crt_externs.h>
#    define environ (*_NSGetEnviron())
#  else
extern char **environ;
#  endif

#endif

#include <fstream>

#include "invariant.h"
#include "signal_catcher.h"

int run(const std::string &what, const std::vector<std::string> &argv)
{
  return run(what, argv, "", "", "");
}

#ifdef _WIN32
#define STDIN_FILENO 0
#define STDOUT_FILENO 1
#define STDERR_FILENO 2
using fdt = HANDLE;
#else
using fdt = int;
#endif

/// open given file to replace either stdin, stderr, stdout
static fdt stdio_redirection(int fd, const std::string &file)
{
#ifdef _WIN32
  fdt result_fd = INVALID_HANDLE_VALUE;
  std::string name;

  SECURITY_ATTRIBUTES SecurityAttributes;
  ZeroMemory(&SecurityAttributes, sizeof SecurityAttributes);
  SecurityAttributes.bInheritHandle = true;

  switch(fd)
  {
  case STDIN_FILENO:
    name = "stdin";
    if(file.empty())
      result_fd = GetStdHandle(STD_INPUT_HANDLE);
    else
      result_fd = CreateFileW(
        widen(file).c_str(),
        GENERIC_READ,
        0,
        &SecurityAttributes,
        OPEN_EXISTING,
        FILE_ATTRIBUTE_READONLY,
        NULL);
    break;

  case STDOUT_FILENO:
    name = "stdout";
    if(file.empty())
      result_fd = GetStdHandle(STD_OUTPUT_HANDLE);
    else
      result_fd = CreateFileW(
        widen(file).c_str(),
        GENERIC_WRITE,
        0,
        &SecurityAttributes,
        CREATE_ALWAYS,
        FILE_ATTRIBUTE_NORMAL,
        NULL);
    break;

  case STDERR_FILENO:
    name = "stderr";
    if(file.empty())
      result_fd = GetStdHandle(STD_ERROR_HANDLE);
    else
      result_fd = CreateFileW(
        widen(file).c_str(),
        GENERIC_WRITE,
        0,
        &SecurityAttributes,
        CREATE_ALWAYS,
        FILE_ATTRIBUTE_NORMAL,
        NULL);
    break;

  default:
    UNREACHABLE;
  }

  if(result_fd == INVALID_HANDLE_VALUE)
    perror(("Failed to open " + name + " file " + file).c_str());

#else

  if(file.empty())
    return fd;

  int flags = 0, mode = 0;
  std::string name;

  switch(fd)
  {
  case STDIN_FILENO:
    flags = O_RDONLY;
    name = "stdin";
    break;

  case STDOUT_FILENO:
  case STDERR_FILENO:
    flags = O_CREAT | O_WRONLY;
    mode = S_IRUSR | S_IWUSR;
    name = fd == STDOUT_FILENO ? "stdout" : "stderr";
    break;

  default:
    UNREACHABLE;
  }

  const fdt result_fd = open(file.c_str(), flags, mode);

  if(result_fd == -1)
    perror(("Failed to open " + name + " file " + file).c_str());
#endif

  return result_fd;
}

#ifndef _WIN32
/// The file that execvp runs for \p what: \p what itself if it contains a
/// slash, and otherwise the first file of that name in the directories of
/// the search path (PATH, or "/bin:/usr/bin" if it is not set) that this
/// process may execute.
static std::string executable_path(const std::string &what)
{
  if(what.find('/') != std::string::npos)
    return what;

  const char *search_path = std::getenv("PATH");
  const std::string directories =
    search_path == nullptr ? "/bin:/usr/bin" : search_path;
  std::size_t begin = 0;
  while(true)
  {
    const std::size_t end = directories.find(':', begin);
    const std::string directory = directories.substr(
      begin, end == std::string::npos ? std::string::npos : end - begin);
    // an empty element names the current directory
    const std::string candidate =
      (directory.empty() ? std::string{"."} : directory) + '/' + what;
    if(access(candidate.c_str(), X_OK) == 0)
      return candidate;
    if(end == std::string::npos)
      return what;
    begin = end + 1;
  }
}

/// Start \p what, found as execvp finds it, with arguments \p argv and with
/// \p stdin_fd, \p stdout_fd and \p stderr_fd as its standard input, output
/// and error, with the signal mask \p signal_mask and with the default
/// action for SIGTERM (which the signal catcher of this process handles).
/// This uses posix_spawnp rather than fork and execvp: fork copies the page
/// tables of this process, which then takes a page fault on its first write
/// to each page, so that running a preprocessor from a CBMC process that
/// holds a large program cost several milliseconds of kernel time, which
/// adding a library model (one run each) paid every time. A file that
/// execvp runs with /bin/sh, as it is not an executable (a shell script
/// without a #! line), is run with /bin/sh here too.
/// \param what: the executable
/// \param argv: the arguments, the first one being the program name
/// \param stdin_fd: the standard input of the child
/// \param stdout_fd: the standard output of the child
/// \param stderr_fd: the standard error of the child
/// \param close_fd: a file descriptor to close in the child, or -1
/// \param signal_mask: the signal mask of the child
/// \return the process id of the child, or -1 if it could not be started,
///   in which case a message saying why has been written to \p stderr_fd
static pid_t spawn_child(
  const std::string &what,
  const std::vector<std::string> &argv,
  int stdin_fd,
  int stdout_fd,
  int stderr_fd,
  int close_fd,
  const sigset_t &signal_mask)
{
  posix_spawn_file_actions_t file_actions;
  posix_spawn_file_actions_init(&file_actions);
  if(close_fd != -1)
    posix_spawn_file_actions_addclose(&file_actions, close_fd);
  if(stdin_fd != STDIN_FILENO)
    posix_spawn_file_actions_adddup2(&file_actions, stdin_fd, STDIN_FILENO);
  if(stdout_fd != STDOUT_FILENO)
    posix_spawn_file_actions_adddup2(&file_actions, stdout_fd, STDOUT_FILENO);
  if(stderr_fd != STDERR_FILENO)
    posix_spawn_file_actions_adddup2(&file_actions, stderr_fd, STDERR_FILENO);

  posix_spawnattr_t attributes;
  posix_spawnattr_init(&attributes);
  sigset_t default_signals;
  sigemptyset(&default_signals);
  sigaddset(&default_signals, SIGTERM);
  posix_spawnattr_setsigdefault(&attributes, &default_signals);
  posix_spawnattr_setsigmask(&attributes, &signal_mask);
  posix_spawnattr_setflags(
    &attributes, POSIX_SPAWN_SETSIGDEF | POSIX_SPAWN_SETSIGMASK);

  // posix_spawnp does not modify the arguments
  std::vector<char *> _argv(argv.size() + 1);
  for(std::size_t i = 0; i < argv.size(); i++)
    _argv[i] = const_cast<char *>(argv[i].c_str());
  _argv[argv.size()] = nullptr;

  pid_t childpid;
  int error = posix_spawnp(
    &childpid, what.c_str(), &file_actions, &attributes, _argv.data(), environ);

  if(error == ENOEXEC)
  {
    // execvp runs a file that is not an executable (a shell script without
    // a #! line) with /bin/sh; posix_spawnp does not
    const std::string path = executable_path(what);
    std::vector<char *> sh_argv{
      const_cast<char *>("/bin/sh"), const_cast<char *>(path.c_str())};
    for(std::size_t i = 1; i < argv.size(); i++)
      sh_argv.push_back(_argv[i]);
    sh_argv.push_back(nullptr);
    error = posix_spawn(
      &childpid,
      "/bin/sh",
      &file_actions,
      &attributes,
      sh_argv.data(),
      environ);
  }

  posix_spawnattr_destroy(&attributes);
  posix_spawn_file_actions_destroy(&file_actions);

  if(error != 0)
  {
    // what the child wrote when it called execvp
    const std::string message =
      "execvp " + what + " failed: " + std::strerror(error) + "\n";
    if(write(stderr_fd, message.data(), message.size()) < 0)
    {
      // nowhere else to report it
    }
    return -1;
  }

  return childpid;
}
#endif

#ifdef _WIN32
// Read
// https://blogs.msdn.microsoft.com/twistylittlepassagesallalike/2011/04/23/everyone-quotes-command-line-arguments-the-wrong-way/
std::wstring quote_windows_arg(const std::wstring &src)
{
  // note that an empty argument requires quotes
  if(src.find_first_of(L" \t\n\v\"") == src.npos && !src.empty())
    return src;

  std::wstring result = L"\"";

  for(auto it = src.begin();; ++it)
  {
    std::size_t NumberBackslashes = 0;

    while(it != src.end() && *it == L'\\')
    {
      ++it;
      ++NumberBackslashes;
    }

    if(it == src.end())
    {
      //
      // Escape all backslashes, but let the terminating
      // double quotation mark we add below be interpreted
      // as a metacharacter.
      //

      result.append(NumberBackslashes * 2, L'\\');
      break;
    }
    else if(*it == L'"')
    {
      //
      // Escape all backslashes and the following
      // double quotation mark.
      //

      result.append(NumberBackslashes * 2 + 1, L'\\');
      result.push_back(*it);
    }
    else
    {
      //
      // Backslashes aren't special here.
      //

      result.append(NumberBackslashes, L'\\');
      result.push_back(*it);
    }
  }

  result.push_back(L'"');

  return result;
}
#endif

#ifdef _WIN32
// https://stackoverflow.com/a/17387176
// Returns the last Win32 error, in string format. Returns an empty string if
// there is no error.
std::string get_last_error_as_string()
{
  // Get the error message, if any.
  DWORD error_message_id = GetLastError();
  if(error_message_id == 0)
    return {};

  LPWSTR message_buffer = nullptr;
  std::size_t size = FormatMessageW(
    FORMAT_MESSAGE_ALLOCATE_BUFFER | FORMAT_MESSAGE_FROM_SYSTEM |
      FORMAT_MESSAGE_IGNORE_INSERTS,
    NULL,
    error_message_id,
    MAKELANGID(LANG_NEUTRAL, SUBLANG_DEFAULT),
    (LPWSTR)&message_buffer,
    0,
    NULL);

  std::wstring message(message_buffer, size);

  // Free the buffer.
  LocalFree(message_buffer);

  return narrow(message);
}
#endif

int run(
  const std::string &what,
  const std::vector<std::string> &argv,
  const std::string &std_input,
  const std::string &std_output,
  const std::string &std_error)
{
#ifdef _WIN32
  // unicode commandline, quoted
  std::wstring cmdline;

  // we replace argv[0] by what
  cmdline = quote_windows_arg(widen(what));

  for(std::size_t i = 1; i < argv.size(); i++)
  {
    cmdline += L" ";
    cmdline += quote_windows_arg(widen(argv[i]));
  }

  PROCESS_INFORMATION piProcInfo;
  STARTUPINFOW siStartInfo;

  ZeroMemory(&piProcInfo, sizeof piProcInfo);
  ZeroMemory(&siStartInfo, sizeof siStartInfo);

  siStartInfo.cb = sizeof siStartInfo;

  siStartInfo.hStdInput = stdio_redirection(STDIN_FILENO, std_input);
  siStartInfo.hStdOutput = stdio_redirection(STDOUT_FILENO, std_output);
  siStartInfo.hStdError = stdio_redirection(STDERR_FILENO, std_error);

  siStartInfo.dwFlags |= STARTF_USESTDHANDLES;

  // CreateProcessW wants to modify the command line
  std::vector<wchar_t> mutable_cmdline(cmdline.begin(), cmdline.end());
  mutable_cmdline.push_back(0); // zero termination
  wchar_t *cmdline_ptr = mutable_cmdline.data();

  BOOL bSuccess = CreateProcessW(
    NULL,         // application name
    cmdline_ptr,  // command line
    NULL,         // process security attributes
    NULL,         // primary thread security attributes
    true,         // handles are inherited
    0,            // creation flags
    NULL,         // use parent's environment
    NULL,         // use parent's current directory
    &siStartInfo, // STARTUPINFO
    &piProcInfo); // PROCESS_INFORMATION

  if(!bSuccess)
  {
    // obtain the error message before doing further system calls
    std::string windows_error = get_last_error_as_string();

    if(!std_input.empty())
      CloseHandle(siStartInfo.hStdInput);
    if(!std_output.empty())
      CloseHandle(siStartInfo.hStdOutput);
    if(!std_error.empty())
      CloseHandle(siStartInfo.hStdError);

    // now re-open the file and write the above error message
    std::ofstream stderr_stream(std_error);
    stderr_stream << windows_error;

    return -1;
  }

  // wait for child to finish
  WaitForSingleObject(piProcInfo.hProcess, INFINITE);

  if(!std_input.empty())
    CloseHandle(siStartInfo.hStdInput);
  if(!std_output.empty())
    CloseHandle(siStartInfo.hStdOutput);
  if(!std_error.empty())
    CloseHandle(siStartInfo.hStdError);

  DWORD exit_code;

  // get exit code
  if(!GetExitCodeProcess(piProcInfo.hProcess, &exit_code))
  {
    CloseHandle(piProcInfo.hProcess);
    CloseHandle(piProcInfo.hThread);
    return -1;
  }

  CloseHandle(piProcInfo.hProcess);
  CloseHandle(piProcInfo.hThread);

  return exit_code;

#else
  int stdin_fd = stdio_redirection(STDIN_FILENO, std_input);
  int stdout_fd = stdio_redirection(STDOUT_FILENO, std_output);
  int stderr_fd = stdio_redirection(STDERR_FILENO, std_error);

  if(stdin_fd == -1 || stdout_fd == -1 || stderr_fd == -1)
    return 1;

  // temporarily suspend all signals
  sigset_t new_mask, old_mask;
  sigemptyset(&new_mask);
  sigprocmask(SIG_SETMASK, &new_mask, &old_mask);

  /* now create new process */
  const pid_t childpid =
    spawn_child(what, argv, stdin_fd, stdout_fd, stderr_fd, -1, old_mask);

  if(childpid >= 0) /* spawn succeeded */
  {
    // must do before resuming signals to avoid race
    register_child(childpid);

    // resume signals
    sigprocmask(SIG_SETMASK, &old_mask, nullptr);

    int status; /* parent process: child's exit status */

    /* wait for child to exit, and store its status */
    while(waitpid(childpid, &status, 0) == -1)
    {
      if(errno == EINTR)
        continue; // try again
      else
      {
        unregister_child();

        perror("Waiting for child process failed");
        if(stdin_fd != STDIN_FILENO)
          close(stdin_fd);
        if(stdout_fd != STDOUT_FILENO)
          close(stdout_fd);
        if(stderr_fd != STDERR_FILENO)
          close(stderr_fd);
        return 1;
      }
    }

    unregister_child();

    if(stdin_fd != STDIN_FILENO)
      close(stdin_fd);
    if(stdout_fd != STDOUT_FILENO)
      close(stdout_fd);
    if(stderr_fd != STDERR_FILENO)
      close(stderr_fd);

    return WEXITSTATUS(status);
  }
  else /* spawn failed */
  {
    // resume signals
    sigprocmask(SIG_SETMASK, &old_mask, nullptr);

    if(stdin_fd!=STDIN_FILENO)
      close(stdin_fd);
    if(stdout_fd!=STDOUT_FILENO)
      close(stdout_fd);
    if(stderr_fd != STDERR_FILENO)
      close(stderr_fd);

    return 1;
  }
#endif
}

/// quote a string for bash and CMD
std::string shell_quote(const std::string &src)
{
  #ifdef _WIN32
  // first check if quoting is needed at all

  if(src.find(' ')==std::string::npos &&
     src.find('"')==std::string::npos &&
     src.find('&')==std::string::npos &&
     src.find('|')==std::string::npos &&
     src.find('(')==std::string::npos &&
     src.find(')')==std::string::npos &&
     src.find('<')==std::string::npos &&
     src.find('>')==std::string::npos &&
     src.find('^')==std::string::npos)
  {
    // seems fine -- return as is
    return src;
  }

  std::string result;

  result+='"';

  for(const char ch : src)
  {
    if(ch=='"')
      result+='"'; // quotes are doubled
    result+=ch;
  }

  result+='"';

  return result;

  #else

  // first check if quoting is needed at all

  bool quotes_needed = false;

  if(src.empty())
    quotes_needed = true;
  else
  {
    for(auto &ch : src)
      if(!isalnum(ch) && ch != '_' && ch != '.' && ch != '/' && ch != '-')
        quotes_needed = true;
  }

  if(!quotes_needed)
  {
    // seems fine -- return as is
    return src;
  }

  std::string result;

  // the single quotes catch everything but themselves!
  result+='\'';

  for(const char ch : src)
  {
    if(ch=='\'')
      result+="'\\''";
    result+=ch;
  }

  result+='\'';

  return result;
  #endif
}

int run(
  const std::string &what,
  const std::vector<std::string> &argv,
  const std::string &std_input,
  std::ostream &std_output,
  const std::string &std_error)
{
  #ifdef _WIN32
  temporary_filet tmpi("tmp.stdout", "");

  int result = run(what, argv, std_input, tmpi(), std_error);

  std::ifstream instream(tmpi());

  if(instream)
    std_output << instream.rdbuf(); // copy

  return result;
  #else
  int pipefd[2];
  if(pipe(pipefd) == -1)
    return -1;

  int stdin_fd = stdio_redirection(STDIN_FILENO, std_input);
  int stdout_fd = pipefd[1];
  int stderr_fd = stdio_redirection(STDERR_FILENO, std_error);

  if(stdin_fd == -1 || stdout_fd == -1 || stderr_fd == -1)
    return 1;

  // temporarily suspend all signals
  sigset_t new_mask, old_mask;
  sigemptyset(&new_mask);
  sigprocmask(SIG_SETMASK, &new_mask, &old_mask);

  /* now create new process; pipefd[0] is unused in the child */
  const pid_t childpid = spawn_child(
    what, argv, stdin_fd, stdout_fd, stderr_fd, pipefd[0], old_mask);

  if(childpid >= 0) /* spawn succeeded */
  {
    // must do before resuming signals to avoid race
    register_child(childpid);

    // resume signals
    sigprocmask(SIG_SETMASK, &old_mask, nullptr);

    close(pipefd[1]); // unused in the parent

    const int buffer_size = 1024;
    std::vector<char> buffer(buffer_size);
    ssize_t bytes_read;

    while((bytes_read = read(pipefd[0], buffer.data(), buffer_size)) > 0)
      std_output.write(buffer.data(), bytes_read);

    int status; /* parent process: child's exit status */

    /* wait for child to exit, and store its status */
    while(waitpid(childpid, &status, 0) == -1)
    {
      if(errno == EINTR)
        continue; // try again
      else
      {
        unregister_child();

        perror("Waiting for child process failed");
        if(stdin_fd != STDIN_FILENO)
          close(stdin_fd);
        if(stdout_fd != STDOUT_FILENO)
          close(stdout_fd);
        if(stderr_fd != STDERR_FILENO)
          close(stderr_fd);
        return 1;
      }
    }

    unregister_child();

    if(stdin_fd != STDIN_FILENO)
      close(stdin_fd);
    if(stdout_fd != STDOUT_FILENO)
      close(stdout_fd);
    if(stderr_fd != STDERR_FILENO)
      close(stderr_fd);

    return WEXITSTATUS(status);
  }
  else /* spawn failed */
  {
    // resume signals
    sigprocmask(SIG_SETMASK, &old_mask, nullptr);

    if(stdin_fd != STDIN_FILENO)
      close(stdin_fd);
    if(stdout_fd != STDOUT_FILENO)
      close(stdout_fd);
    if(stderr_fd != STDERR_FILENO)
      close(stderr_fd);

    return 1;
  }
#endif
}
