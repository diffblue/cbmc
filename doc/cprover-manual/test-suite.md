[CPROVER Manual TOC](../)

# Test Suite Generation with CBMC

## A Small Tutorial with a Case Study

We assume that CBMC is installed on your system. If not, follow
[these instructions](../installation/).

CBMC can be used to automatically generate test cases that satisfy a
certain [code coverage](https://en.wikipedia.org/wiki/Code_coverage)
criteria. Common coverage criteria include branch coverage, condition
coverage and [Modified Condition/Decision Coverage
(MC/DC)](https://en.wikipedia.org/wiki/Modified_condition/decision_coverage).
Among others, MC/DC is required by several avionics software development
guidelines to ensure adequate testing of safety critical software.
Briefly, in order to satisfy MC/DC, for every conditional statement
containing boolean decisions, each Boolean variable should be evaluated
one time to "true" and one time to "false", in a way that affects the
outcome of the decision.

In the following, we are going to demonstrate how to apply the test
suite generation functionality in CBMC, by means of a case study. The
following program is an excerpt from a real-time embedded benchmark
[PapaBench](https://www.irit.fr/recherches/ARCHI/MARCH/rubrique.php3?id_rubrique=97),
and implements part of a fly-by-wire autopilot for an Unmanned Aerial
Vehicle (UAV). We have adjusted it slightly for our purposes.

The aim of function `climb_pid_run` is to control the vertical climb of
the UAV. Details on the theory behind this operation are documented in
the [wiki](https://wiki.paparazziuav.org/wiki/Theory_of_Operation) for
the Paparazzi UAV project. The behavior of this simple controller,
supposing that the desired speed is 0.5 meters per second, is plotted in
the figure below.

![The pid controller](https://github.com/diffblue/cbmc/raw/develop/doc/assets/pid.png "The pid controller")

```
01: // CONSTANTS:
02: #define MAX_CLIMB_SUM_ERR 10
03: #define MAX_CLIMB 1
04:
05: #define CLOCK 16
06: #define MAX_PPRZ (CLOCK*600)
07:
08: #define CLIMB_LEVEL_GAZ 0.31
09: #define CLIMB_GAZ_OF_CLIMB 0.75
10: #define CLIMB_PITCH_OF_VZ_PGAIN 0.05
11: #define CLIMB_PGAIN -0.03
12: #define CLIMB_IGAIN 0.1
13:
14: const float pitch_of_vz_pgain=CLIMB_PITCH_OF_VZ_PGAIN;
15: const float climb_pgain=CLIMB_PGAIN;
16: const float climb_igain=CLIMB_IGAIN;
17: const float nav_pitch=0;
18:
19: /** PID function INPUTS */
20: // The user input: target speed in vertical direction
21: float desired_climb;
22: // Vertical speed of the UAV detected by GPS sensor
23: float estimator_z_dot;
24:
25: /** PID function OUTPUTS */
26: float desired_gaz;
27: float desired_pitch;
28:
29: /** The state variable: accumulated error in the control */
30: float climb_sum_err=0;
31:
32: /** Computes desired_gaz and desired_pitch */
33: void climb_pid_run()
34: {
35:
36:   float err=estimator_z_dot-desired_climb;
37:
38:   float fgaz=climb_pgain*(err+climb_igain*climb_sum_err)+CLIMB_LEVEL_GAZ+CLIMB_GAZ_OF_CLIMB*desired_climb;
39:
40:   float pprz=fgaz*MAX_PPRZ;
41:   desired_gaz=((pprz>=0 && pprz<=MAX_PPRZ) ? pprz : (pprz>MAX_PPRZ ? MAX_PPRZ : 0));
42:
43:   /** pitch offset for climb */
44:   float pitch_of_vz=(desired_climb>0) ? desired_climb*pitch_of_vz_pgain : 0;
45:   desired_pitch=nav_pitch+pitch_of_vz;
46:
47:   climb_sum_err=err+climb_sum_err;
48:   if (climb_sum_err>MAX_CLIMB_SUM_ERR) climb_sum_err=MAX_CLIMB_SUM_ERR;
49:   if (climb_sum_err<-MAX_CLIMB_SUM_ERR) climb_sum_err=-MAX_CLIMB_SUM_ERR;
50:
51: }
52:
53: float nondet_float(void);
54:
55: int main()
56: {
57:
58:   while(1)
59:   {
60:     /** Non-deterministic input values */
61:     desired_climb=nondet_float();
62:     estimator_z_dot=nondet_float();
63:
64:     /** Range of input values */
65:     __CPROVER_assume(desired_climb>=-MAX_CLIMB && desired_climb<=MAX_CLIMB);
66:     __CPROVER_assume(estimator_z_dot>=-MAX_CLIMB && estimator_z_dot<=MAX_CLIMB);
67:
68:     __CPROVER_input("desired_climb", desired_climb);
69:     __CPROVER_input("estimator_z_dot", estimator_z_dot);
70:
71:     climb_pid_run();
72:
73:     __CPROVER_output("desired_gaz", desired_gaz);
74:     __CPROVER_output("desired_pitch", desired_pitch);
75:
76:   }
77:
78:   return 0;
79: }
```

To test the PID controller, we construct a main control loop,
which repeatedly invokes the function `climb_pid_run` (line 71). This
PID function has two input variables: the desired speed `desired_climb`
and the estimated speed `estimator_z_dot`. In the beginning of each loop
iteration, values of the inputs are assigned non-deterministically:
`nondet_float` is declared in line 53, but not defined, and CBMC treats
a call of such a function whose name begins with `nondet_` as returning
a non-deterministic value of its return type (see
[Nondeterminism](../modeling/nondeterminism/)). Without the declaration,
`nondet_float` would implicitly be declared to return `int`, and the
inputs would only take integral values.
Subsequently, the `__CPROVER_assume` statement in lines 65 and 66
guarantees that both values are bounded within a valid range. The
`__CPROVER_input` and `__CPROVER_output` will help clarify the inputs
and outputs of interest for generating test suites.

To demonstrate the automatic test suite generation in CBMC, we call the
following command:

    cbmc pid.c --cover mcdc --show-test-suite --unwind 6

We'll describe those command line options one by one. The option `--cover mcdc`
specifies the code coverage criterion, and `--show-test-suite` requests that a
test suite be printed. There
are four conditional statements in the PID function: in lines 41,
44, 48, and 49. To satisfy MC/DC, the test suite has to meet
multiple requirements. For instance, each conditional statement needs to
evaluate to *true* and *false*. Consider the condition
`"pprz>=0 && pprz<=MAX_PPRZ"` in line 41. CBMC instruments three
coverage goals to control the respective evaluated results of
`"pprz>=0"` and `"pprz<=MAX_PPRZ"`. They
satisfy the MC/DC rules. They are the first goals in the coverage
results that CBMC prints:

    ** coverage results:
    [climb_pid_run.coverage.1] file pid.c line 41 function climb_pid_run MC/DC independence condition '!(pprz >= FLOAT_TYPECAST(0, float, __CPROVER_rounding_mode)) && pprz <= FLOAT_TYPECAST(16 * 600, float, __CPROVER_rounding_mode)': SATISFIED
    [climb_pid_run.coverage.2] file pid.c line 41 function climb_pid_run MC/DC independence condition 'pprz >= FLOAT_TYPECAST(0, float, __CPROVER_rounding_mode) && !(pprz <= FLOAT_TYPECAST(16 * 600, float, __CPROVER_rounding_mode))': SATISFIED
    [climb_pid_run.coverage.3] file pid.c line 41 function climb_pid_run MC/DC independence condition 'pprz >= FLOAT_TYPECAST(0, float, __CPROVER_rounding_mode) && pprz <= FLOAT_TYPECAST(16 * 600, float, __CPROVER_rounding_mode)': SATISFIED
    ...

Note that `MAX_PPRZ` is defined as 16 \* 600 in line 06 of the program.
As `pprz` is a `float`, the integers 0 and 16 \* 600 are converted to
`float` for the comparisons.
`FLOAT_TYPECAST(0, float, __CPROVER_rounding_mode)` denotes this
conversion of 0, which uses the current rounding mode.

The name in brackets, for example `climb_pid_run.coverage.1`, is the id
of the goal, which CBMC assigns automatically. `SATISFIED` means that a
test in the test suite covers the goal, and `FAILED` means that CBMC
found no execution (within the bound given by `--unwind`) that covers
it. In addition to the 17 goals in the PID function, CBMC instruments
20 goals in `main`: two for the condition of the loop in line 58, and nine for
each of the conditions of the `__CPROVER_assume` statements in lines 65
and 66. After the coverage results, CBMC prints how many goals are
covered:

    ** 36 of 37 covered (97.3%)

The goal that is not covered is `main.coverage.1`, which requires the
condition `1 != 0` of `while(1)` in line 58 to be false.

Then CBMC prints the test suite, one test per line:

    Test suite:
    desired_climb=7.522246e-37f, estimator_z_dot=7.523187e-37f, desired_climb=-0.468751f, estimator_z_dot=1.906493f, desired_climb=7.395920e-6f, estimator_z_dot=-0.000012f, desired_climb=4.0625f, estimator_z_dot=-6.975747f, desired_climb=7.501036f, estimator_z_dot=6.164059f, desired_climb=-105.988327f, estimator_z_dot=-201.997116f
    desired_climb=3.458905e+19f, estimator_z_dot=-2.771306e+19f, desired_climb=-0.474904f, estimator_z_dot=1.900339f, desired_climb=3.712856e-6f, estimator_z_dot=4.0f, desired_climb=-4.8125f, estimator_z_dot=6.975282f, desired_climb=-7.876036f, estimator_z_dot=-6.039059f, desired_climb=105.988327f, estimator_z_dot=201.997116f
    desired_climb=-6.345963e+21f, estimator_z_dot=-6.401380e+21f, desired_climb=-0.474904f, estimator_z_dot=1.900339f, desired_climb=3.712856e-6f, estimator_z_dot=4.0f, desired_climb=-4.8125f, estimator_z_dot=6.975282f, desired_climb=-7.876036f, estimator_z_dot=-6.039059f, desired_climb=105.988327f, estimator_z_dot=201.997116f
    desired_climb=-1.821461e-17f, estimator_z_dot=-1.840431e-17f, desired_climb=1.896688f, estimator_z_dot=-2.103312f, desired_climb=0.243317f, estimator_z_dot=4.118313f, desired_climb=-1.414267e-38f, estimator_z_dot=0.635559f, desired_climb=-752.489075f, estimator_z_dot=-528.999634f, desired_climb=105.988327f, estimator_z_dot=201.997116f
    desired_climb=9.263567e-7f, estimator_z_dot=-1.999999f, desired_climb=-2.584229f, estimator_z_dot=9.406286f, desired_climb=1480.37146f, estimator_z_dot=-62654.375f, desired_climb=1.414267e-38f, estimator_z_dot=-0.500007f, desired_climb=-21.465942f, estimator_z_dot=-4099.99707f, desired_climb=-105.988327f, estimator_z_dot=-201.997116f
    desired_climb=9.639087e-35f, estimator_z_dot=9.627332e-35f, desired_climb=-0.413355f, estimator_z_dot=-0.413355f, desired_climb=-3.081582e-33f, estimator_z_dot=-3.081488e-33f, desired_climb=-1.000002f, estimator_z_dot=-0.992188f, desired_climb=-2.076913e+34f, estimator_z_dot=-2.077075e+34f, desired_climb=-0.0f, estimator_z_dot=-1.179750e+7f
    desired_climb=0.999821f, estimator_z_dot=3.844500e-6f, desired_climb=-0.500768f, estimator_z_dot=0.499232f, desired_climb=-1.779017e-9f, estimator_z_dot=-2.144539e-9f, desired_climb=0.000183f, estimator_z_dot=2.868073e-7f, desired_climb=-9.183550e-41f, estimator_z_dot=-0.000074f, desired_climb=-1.310761e+5f, estimator_z_dot=-1.310601e+5f
    desired_climb=-1.0f, estimator_z_dot=1.0f, desired_climb=-1.0f, estimator_z_dot=1.0f, desired_climb=0.851387f, estimator_z_dot=1.0f, desired_climb=-1.0f, estimator_z_dot=1.0f, desired_climb=-1.0f, estimator_z_dot=1.0f, desired_climb=-1.0f, estimator_z_dot=0.875f
    desired_climb=1.0f, estimator_z_dot=-1.0f, desired_climb=0.125f, estimator_z_dot=-1.0f, desired_climb=1.0f, estimator_z_dot=-1.0f, desired_climb=-0.124939f, estimator_z_dot=-1.0f, desired_climb=1.0f, estimator_z_dot=-0.999969f, desired_climb=1.0f, estimator_z_dot=-1.0f

A test lists the values of the inputs that `__CPROVER_input` records,
in the order of the loop iterations: `desired_climb` and
`estimator_z_dot` of the first iteration, then those of the second
iteration, and so on. In each iteration, `main` passes them to the PID
function `climb_pid_run`. The values depend on the version of CBMC and
on the SAT solver, so you may see different ones.

For every test, CBMC prints the values of all six iterations. A test
ends, however, at the first `__CPROVER_assume` whose condition is false, and
some goals require exactly that. For example, `main.coverage.4`
requires `desired_climb <= 1` in line 65 to be false, and the second
test covers it with `desired_climb=3.458905e+19f` in the first
iteration. The program does not get past this assumption, so the values
that CBMC prints for the later iterations of this test are not used.

The plain-text test suite does not show which goals each test covers.
With the option `--xml-ui`, CBMC prints its output in XML:

    cbmc pid.c --cover mcdc --show-test-suite --unwind 6 --xml-ui

Each coverage goal is a `<goal>` element with its id, description,
status and location, and each test is a `<test>` element that lists the
inputs and then the ids of all goals that the test covers. Multiple
coverage goals can share a test, when the corresponding execution of
the program satisfies all these goals at the same time. For example,
the eighth test is:

    <test>
      <inputs>
        <input id="desired_climb">
          <float binary="10111111011111111111111111111111" width="32">-1</float>
        </input>
        <input id="estimator_z_dot">
          <float binary="00111111100000000000000000000000" width="32">1</float>
        </input>
        ...
      </inputs>
      <goal id="climb_pid_run.coverage.1"/>
      <goal id="climb_pid_run.coverage.3"/>
      ...
      <goal id="climb_pid_run.coverage.15"/>
      <goal id="climb_pid_run.coverage.16"/>
      <goal id="main.coverage.2"/>
      ...
    </test>

The decimal numbers are rounded; the `binary` attribute gives the exact
bits of each value. The first value, printed as `-1` (and as `-1.0f` in
the plain-text test suite), is -0.99999994, the `float` next to -1
towards zero.

The option `--unwind 6` unwinds the loop inside the main function body
six times. To achieve complete coverage on all the
instrumented goals in the PID function `climb_pid_run`, the loop must be
unwound enough times. For example, `climb_pid_run` needs to
be called at least six times for evaluating the condition
`climb_sum_err>MAX_CLIMB_SUM_ERR` in line 48 to *true* (goal
`climb_pid_run.coverage.15`): `climb_sum_err` starts at 0, and each call
adds `err`, which is at most 2, so after five calls `climb_sum_err` is
at most 10. This corresponds
to the eighth test. With `--unwind 5`, CBMC covers only 34 of the 37
goals: besides `main.coverage.1`, it does not cover this goal and
`climb_pid_run.coverage.17`, for `climb_sum_err<-MAX_CLIMB_SUM_ERR` in
line 49 to be *true*. To learn
more about loop unwinding take a look at [Understanding Loop
Unwinding](../cbmc/unwinding/).

In this tutorial, we present the automatic test suite generation
functionality of CBMC, by applying the MC/DC code coverage criterion to
a PID controller case study. In addition to `--cover mcdc`, other
coverage criteria such as `branch`, `decision`, and `path` are also
available when calling CBMC.

## Coverage Criteria

The table below summarizes the coverage criteria that CBMC supports.

Criterion |Definition
----------|----------
assertion |For every assertion, generate a test that reaches it
assume    |For every assume, generate tests before and after the assume statement to indicate coverage before and after it
location  |For every location, generate a test that reaches it
branch    |Generate a test for every branch outcome
decision  |Generate a test for both outcomes of every Boolean expression that is not an operand of a propositional connective
condition |Generate a test for both outcomes of every Boolean expression
mcdc      |Modified Condition/Decision Coverage (MC/DC)
path      |Bounded path coverage
cover     |Generate a test for every `__CPROVER_cover` statement

