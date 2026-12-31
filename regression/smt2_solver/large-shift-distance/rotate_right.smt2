(set-logic QF_BV)
(declare-const x (_ BitVec 8))
; 2147483651 = 2^31 + 3, which is 3 modulo the width
(assert (not (= ((_ rotate_right 2147483651) x) ((_ rotate_right 3) x))))
(check-sat)
