; b is an array of arrays and i equals 0, so (select b i) is the array
; (select b #x00), which is a: the element read through i is (select a #x00),
; hence unsat.
(set-logic QF_ABV)
(declare-fun a () (Array (_ BitVec 8) (_ BitVec 8)))
(declare-fun b () (Array (_ BitVec 8) (Array (_ BitVec 8) (_ BitVec 8))))
(declare-fun i () (_ BitVec 8))
(assert (= (select b #x00) a))
(assert (= i #x00))
(assert (not (= (select (select b i) #x00) (select a #x00))))
(check-sat)
