(set-logic ABV)

; ?i is an 8-bit index in x and a 16-bit index in y
(declare-fun a () (Array (_ BitVec 8) (_ BitVec 8)))
(declare-fun b () (Array (_ BitVec 16) (_ BitVec 8)))
(define-fun x () (Array (_ BitVec 8) (_ BitVec 8))
  (store a #x00
    (ite (forall ((?i (_ BitVec 8))) (= (select a ?i) #x00)) #x01 #x02)))
(define-fun y () (Array (_ BitVec 16) (_ BitVec 8))
  (store b #x0000
    (ite (forall ((?i (_ BitVec 16))) (= (select b ?i) #x00)) #x01 #x02)))
(assert (not (= (select x #x01) (select a #x01))))

(check-sat)
