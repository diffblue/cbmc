; b is an array of arrays and i equals j, so (select b i) and (select b j) are
; the same array, hence unsat.
(set-logic QF_ABV)
(declare-fun i () (_ BitVec 8))
(declare-fun j () (_ BitVec 8))
(declare-fun b () (Array (_ BitVec 8) (Array (_ BitVec 8) (_ BitVec 8))))
(assert (= i j))
(assert (not (= (select (select b i) #x01) (select (select b j) #x01))))
(check-sat)
