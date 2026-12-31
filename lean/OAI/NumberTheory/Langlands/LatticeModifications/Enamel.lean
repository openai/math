module

public import OAI.NumberTheory.Langlands.LatticeModifications.AtRate

/-!
# Pairing formula with an isomorphism
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open scoped Ac
open Depths

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
  {A B D : FB C} {W h : ℝ}
  (e : IsoA (A ⊗ₒ B) D)
  {x x' : Sb (win W A)} {y y' : Sb (win W B)}

def enamel (h : ℝ) (x : Sb (win W A)) (y : Sb (win W B)) : Sb (win W D) :=
  ((win W).map e.hom).push (facet h x y)

lemma enamel_le (hx : Killed h x.obj) (hy : Killed h y.obj) (hx' : x' ≤ x) (hy' : y' ≤ y) :
    enamel e h x' y' ≤ enamel e h x y :=
  Mor.push_mono _ (facet_le _ hx hy hx' hy')

variable (hw : 0 ≤ W)
include hw

lemma enamel_sup_left (hx : Killed h x.obj) (hx' : Killed h x'.obj) (hy : Killed h y.obj) :
    enamel e h (x ⊔ x') y = enamel e h x y ⊔ enamel e h x' y := by
  rw [enamel, facet_sup_left hw hx hx' hy, Mor.push_sup]; rfl

lemma enamel_sup_right (hx : Killed h x.obj) (hy : Killed h y.obj) (hy' : Killed h y'.obj) :
    enamel e h x (y ⊔ y') = enamel e h x y ⊔ enamel e h x y' := by
  rw [enamel, facet_sup_right hw hx hy hy', Mor.push_sup]; rfl

lemma enamel_bot_left (hy : Killed h y.obj) : enamel e h ⊥ y = ⊥ := by
  rw [enamel, facet_bot_left hw hy, Mor.push_bot]

lemma enamel_bot_right (hx : Killed h x.obj) : enamel e h x ⊥ = ⊥ := by
  rw [enamel, facet_bot_right hw hx, Mor.push_bot]

lemma enamel_tau_right (hx : Killed h x.obj) (hy : Killed h y.obj) (s) :
    enamel e h x ((tau s _).push y) = (tau s _).push (enamel e h x y) := by
  rw [enamel, enamel, ← Mor.seq_push, ← tau_nat, Mor.seq_push]
  congr 1
  apply (facet_iso hw A B).monic.push_injective
  rw [push_facet hw, ← diamond_tau hx hy, ← Mor.seq_push, tau_nat,
    Mor.seq_push, push_facet hw]

lemma enamel_tau_left (hx : Killed h x.obj) (hy : Killed h y.obj) (s) :
    enamel e h ((tau s _).push x) y = (tau s _).push (enamel e h x y) := by
  rw [enamel, enamel, ← Mor.seq_push, ← tau_nat, Mor.seq_push]
  congr 1
  apply (facet_iso hw A B).monic.push_injective
  rw [push_facet hw, ← Mor.seq_push, tau_nat, Mor.seq_push, push_facet hw]
  rw [← diamond_braid _ _ hy hx, ← diamond_braid _ _ hy (killed_cut_push hx _),
    ← diamond_tau hy hx, ← Mor.seq_push, tau_nat, Mor.seq_push]

variable [Subsingleton (Eval C)]

lemma gap_enamel_left (hx : Killed h x.obj) (hx' : Killed h x'.obj) (hy : Killed h y.obj) :
    gap (enamel e h x y) (enamel e h x' y) ≤ gap x x' * rate y := by
  have hm : ((win W).map e.hom).Monic := ((win W).iso e).hom_monic
  rw [enamel, enamel, cost_injective hm, ← cost_injective (facet_iso hw A B).monic,
    push_facet hw, push_facet hw]
  exact diamond_gap_left hx hx' hy

lemma gap_enamel_right (hx : Killed h x.obj) (hy : Killed h y.obj) (hy' : Killed h y'.obj) :
    gap (enamel e h x y) (enamel e h x y') ≤ rate x * gap y y' := by
  have hm : ((win W).map e.hom).Monic := ((win W).iso e).hom_monic
  rw [enamel, enamel, cost_injective hm, ← cost_injective (facet_iso hw A B).monic,
    push_facet hw, push_facet hw]
  exact diamond_gap_right hx hy hy'

lemma AtRate.enamel {r s} (hx : AtRate h r x) (hy : AtRate h s y) :
    AtRate h (r * s) (enamel e h x y) :=
  (hx.facet hw hy).push _

lemma gap_enamel (hx : Killed h x.obj) (hy : Killed h y.obj)
    (hx' : Killed h x'.obj) (hy' : Killed h y'.obj) :
    gap (enamel e h x y) (enamel e h x' y') ≤
      gap x x' * rate y + rate x * gap y y' := by
  let p := x ⊓ x'
  have hp : Killed h p.obj := killed_cut_mono hx inf_le_left
  refine (gap_triangle _ (enamel e h p y) _).trans (add_le_add ?_ ?_)
  · simpa only [p, gap, ← inf_assoc, inf_idem] using gap_enamel_left e hw hx hp hy
  · refine (gap_anti_right (enamel_le e hx' hy' (show p ≤ x' from inf_le_right) le_rfl) _).trans ?_
    exact (gap_enamel_right e hw hp hy hy').trans
      (mul_le_mul_of_nonneg_right (rate_le inf_le_left) (gap_nonneg ..))

end OAI.NumberTheory.Langlands.LatticeModifications
