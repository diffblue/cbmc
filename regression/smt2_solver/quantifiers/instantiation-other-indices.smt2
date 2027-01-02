; The body also reads b at i + i, 2 * i and 2 * i + i, which are not the
; variable plus an offset: they give no instantiation terms. The read a[3]
; still gives the instance i = 3, which is false.
(declare-fun a () (Array (_ BitVec 8) (_ BitVec 8)))
(declare-fun b () (Array (_ BitVec 8) (_ BitVec 8)))
(declare-fun n () (_ BitVec 8))
(assert (forall ((i (_ BitVec 8)))
  (=> (bvult i n)
      (and (= (select a i) #x00)
           (= (select b (bvadd i i)) (select b (bvmul #x02 i)))
           (bvule (select b (bvadd (bvmul #x02 i) i)) #xff)))))
(assert (= (select b #x05) #x07))
(assert (bvult #x03 n))
(assert (not (= (select a #x03) #x00)))
(check-sat)
