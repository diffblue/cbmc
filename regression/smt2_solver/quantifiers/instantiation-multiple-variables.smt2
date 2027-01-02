; The elements of a below n are all equal, n > 1 and a[0] != a[1]: the
; instance i = 1, j = 0 is false, which takes two rounds of instantiation,
; one variable at a time.
(declare-fun a () (Array (_ BitVec 8) (_ BitVec 8)))
(declare-fun n () (_ BitVec 8))
(assert (forall ((i (_ BitVec 8)) (j (_ BitVec 8)))
  (=> (and (bvult i n) (bvult j n)) (= (select a i) (select a j)))))
(assert (bvult #x01 n))
(assert (not (= (select a #x00) (select a #x01))))
(check-sat)
