import BigIntDiv.Digits
import BigIntDiv.Prims
import BigIntDiv.GuessQ
import BigIntDiv.LongDiv
import BigIntDiv.Div
import BigIntDiv.Assign
import BigIntDiv.Machine

/-!
# A proof of `BigInt::div`, `operator/=` and `operator%=`

See `README.md`.  The main theorems are `BigIntDiv.div_spec` and
`BigIntDiv.div_canonical` in `BigIntDiv/Div.lean`, and
`BigIntDiv.assign_spec` and `BigIntDiv.assign_canonical` in
`BigIntDiv/Assign.lean`; `BigIntDiv/Machine.lean` covers the conversions to
and from `llong_t` and `ullong_t`.
-/
