module

public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Interval

/-!
Descend fee from a restriction to interval map.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness.WC.Bundle
open Stage.Obj

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]
variable {A B : W.Bundle}
variable (D N : A.obj.Cut) (dn : D ≤ N) (hd : A.Good D) (hn : A.Good N)
variable {k : ℝ}

theorem fee_cls_iff {f : D.interval N ⟶ₒ B.obj} :
    (A.interval D N dn hd hn).Fee B f k ↔
      (A.sub N hn).Fee B (f.comp (D.cls N)) k := by
  have hp := A.integral_cls D N dn hd hn
  refine ⟨fun h => h.comp_integral hp, fee_of_pre_epi hp (D.cls_surjective N) ?_⟩
  have e : N.incl.map (D.cls N).ker = D := by
    change D.pre N ⊥ = D
    rw [D.pre_bot,inf_eq_right.mpr dn]
  rw [deg_sub,e,deg_top,deg_top,mass_interval,mass_sub,hd.price,← WithBot.coe_add,
    add_sub_cancel]

theorem fee_intervalMap_of_restrict (E M : B.obj.Cut) (em : E ≤ M)
    (he : B.Good E) (hm : B.Good M) {f : A.obj ⟶ₒ B.obj}
    (ld : f.map D ≤ E) (ln : f.map N ≤ M) (h : (A.sub N hn).Fee B (f.comp N.incl) k) :
    (A.interval D N dn hd hn).Fee (B.interval E M em he hm)
      (f.intervalMap D N E M ld ln) k := by
  rw [fee_cls_iff D N dn hd hn]
  have comm : (f.intervalMap D N E M ld ln).comp (D.cls N) =
      (E.cls M).comp (f.subMap N M ln) :=
    Hom.ext fun x => f.intervalMap_cls D N E M ld ln x
  rw [comm]
  have r : (A.sub N hn).Fee (B.sub M hm) (f.subMap N M ln) k :=
    (fee_incl_iff hm).mpr h
  exact (B.integral_cls E M em he hm).comp_fee r

end OAI.NumberTheory.ShaFiniteness.WC.Bundle
