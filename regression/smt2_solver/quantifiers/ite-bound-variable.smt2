(declare-const x Bool)
(declare-const y Bool)

; In the then-branch the free x is true, but the x bound by forall is a
; different variable: the simplifier must not replace it by true.
(simplify (ite x (forall ((x Bool)) x) y))
