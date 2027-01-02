#!/bin/sh
# A native compiler that terminates its parent, goto-gcc, with SIGTERM when
# asked to compile. Otherwise, such as when goto-gcc determines the version of
# the native compiler, it runs gcc.
case " $* " in
  *" -c "*)
    kill -s TERM "$PPID"
    exit 1
    ;;
esac
exec gcc "$@"
