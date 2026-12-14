(set-logic QF_BV)
(declare-const x (_ BitVec 8))
; 2147483649 = 2^31 + 1, which is 1 modulo the width
(assert (not (= ((_ rotate_left 2147483649) x) ((_ rotate_left 1) x))))
(check-sat)
