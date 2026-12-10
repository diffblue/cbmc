; unsat remains valid when an assertion is dropped
(set-logic QF_BV)
(assert (= #x01 #x01 #x02))
(assert false)
(check-sat)
