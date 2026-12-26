; integer division is not supported; must not answer sat
(set-logic QF_LIA)
(check-sat-assuming ((not (= (div (- 7) 2) (- 4)))))
