; a is sorted below n > 2, but a[1] > a[2]: the read a[i - 1] and the read
; a[1] give the instance i = 2, which is false.
(declare-fun a () (Array (_ BitVec 8) (_ BitVec 8)))
(declare-fun n () (_ BitVec 8))
(assert (forall ((i (_ BitVec 8)))
  (=> (and (bvult #x00 i) (bvult i n))
      (bvule (select a (bvsub i #x01)) (select a i)))))
(assert (bvult #x02 n))
(assert (bvugt (select a #x01) (select a #x02)))
(check-sat)
