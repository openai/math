module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Tests
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Chart

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
open Entangle
open scoped Matrix.Norms.Elementwise
variable {L : Type} [CompleteLattice L] [Ranked L]

structure Separate (c : Chart L (Fin 2)) (X Z : L) : Prop where
  disjoint : Disjoint X Z
  left : c.reg X
  right : c.reg Z
  deg {U} : U ∈ tests (Fin 2) → c.d U (X ⊔ Z) = c.d U X + c.d U Z

variable {c : Chart L (Fin 2)} {X Z : L} {U : Test₂}

lemma sup_cap (h : Disjoint X Z) {P : L} (hp : P ≤ Z) : (X ⊔ P) ⊓ Z = P := by
  rw [sup_comm, sup_inf_assoc_of_le _ hp, h.eq_bot, sup_bot_eq]

lemma collapse (h : Disjoint X Z) {P T : L} (hp : P ≤ Z) (ht : T ≤ Z) :
    T ⊓ (X ⊔ P) = T ⊓ P := by
  rw [← inf_eq_left.mpr ht, inf_assoc, inf_comm Z, sup_cap h hp, inf_eq_left.mpr ht]

omit [Ranked L] in
lemma bill (hu : U ∈ tests (Fin 2)) (hx : c.reg X) (hz : c.reg Z) :
    c.d U X + c.d U Z ≤ c.d U (X ⊔ Z) + c.d U (X ⊓ Z) :=
  c.supermod _ hu hx hz

omit [Ranked L] in
lemma zero_bill (c : Chart L (Fin 2)) (U) : c.d U ⊥ = 0 := by
  simp [Chart.d,c.deg_bot]

lemma rank_sep [CutOK L] (h : Disjoint X Z) : rk (X ⊔ Z) = rk X + rk Z := by
  rw [← rk_sup_add_rk_inf,h.eq_bot,rk_bot,add_zero]

namespace Separate
variable (h : Separate c X Z)
include h

omit [Ranked L] in
lemma symm : Separate c Z X :=
  ⟨h.disjoint.symm,h.right,h.left,fun hu => by rw [sup_comm,h.deg hu,add_comm]⟩

lemma shrink {Q} (hq : Q ≤ Z) (rq : c.reg Q) : Separate c X Q := by
  have dis := h.disjoint.mono_right hq
  refine ⟨dis,h.left,rq,fun hu => ?_⟩
  apply le_antisymm
  · have d := bill hu (c.reg_sup h.left rq) h.right
    rw [sup_assoc,sup_eq_right.mpr hq,h.deg hu,sup_cap h.disjoint hq] at d
    linarith
  · have d := bill hu h.left rq
    rwa [dis.eq_bot, zero_bill,add_zero] at d

lemma sub {P Q} (hp : P ≤ X) (hq : Q ≤ Z) (rp : c.reg P) (rq : c.reg Q) : Separate c P Q :=
  (h.symm.shrink hp rp).symm.shrink hq rq

end Separate
end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
