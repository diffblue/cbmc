#!/bin/sh
# Test that solver child processes are terminated when CBMC is killed by
# SIGKILL or SIGTERM. With SIGKILL, this relies on the parent death signal
# (PR_SET_PDEATHSIG on Linux, PROC_PDEATHSIG_CTL on FreeBSD; other systems have
# none). With SIGTERM, CBMC must itself be terminated by SIGTERM
# (exit status 143 in the shell), not exit from its signal handler.
# Usage: test_orphan.sh <path to cbmc> KILL|TERM, in the directory of the test.

CBMC=$1
SIGNAL=$2
[ -x "$CBMC" ] || { echo "FAILED: cannot find cbmc"; exit 1; }

PIDFILE=/tmp/cbmc_test_solver_$$.pid
rm -f "$PIDFILE"
trap "rm -f $PIDFILE fake_solver_tmp_$$.sh" EXIT

# Create a solver script with our unique PID file
cat > fake_solver_tmp_$$.sh <<EOF
#!/bin/sh
trap '' PIPE
echo \$\$ > $PIDFILE
while read line; do :; done
sleep 60
EOF
chmod +x fake_solver_tmp_$$.sh

# Launch CBMC
$CBMC main.c \
  --incremental-smt2-solver ./fake_solver_tmp_$$.sh \
  >/dev/null 2>&1 &
CBMC_PID=$!

# Wait for solver to write its PID
for i in 1 2 3 4 5; do
  [ -s "$PIDFILE" ] && break
  sleep 1
done

if [ ! -s "$PIDFILE" ]; then
  echo "FAILED: solver did not start"
  kill $CBMC_PID 2>/dev/null
  exit 1
fi

SOLVER_PID=$(cat "$PIDFILE")

# Kill CBMC with SIGKILL (cannot clean up) or SIGTERM
kill -s "$SIGNAL" $CBMC_PID 2>/dev/null
wait $CBMC_PID 2>/dev/null
CBMC_STATUS=$?

if [ "$SIGNAL" = TERM ] && [ "$CBMC_STATUS" -ne 143 ]; then
  echo "FAILED: CBMC was not terminated by SIGTERM (status $CBMC_STATUS)"
  kill -9 "$SOLVER_PID" 2>/dev/null
  exit 1
fi

# Give kernel time to deliver PDEATHSIG
sleep 2

if kill -0 "$SOLVER_PID" 2>/dev/null; then
  echo "FAILED: solver is still running (orphan)"
  kill "$SOLVER_PID" 2>/dev/null
  exit 1
fi

echo "PASSED"
