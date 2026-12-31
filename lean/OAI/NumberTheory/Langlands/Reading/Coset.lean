module

public import OAI.NumberTheory.Langlands.PagesDefs
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Coset readings on finite abelian groups

A subgroup defines a reading hiding that subgroup; its fibers are the cosets.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Reading
noncomputable section

variable {G : Type} [AddCommGroup G]

theorem coset_ncard (H : AddSubgroup G) (x : G) :
    {y | (QuotientAddGroup.leftRel H).r x y}.ncard = Nat.card H := by
  rw [show Nat.card H = (H : Set G).ncard from Nat.card_coe_set_eq _]
  refine Set.BijOn.ncard_eq (f := (-x + ·))
    ⟨fun y hy ↦ QuotientAddGroup.leftRel_apply.mp hy, (add_right_injective _).injOn, ?_⟩
  intro y hy
  have he : -x + (x + y) = y := by rw [← add_assoc, neg_add_cancel, zero_add]
  exact ⟨x + y, QuotientAddGroup.leftRel_apply.mpr (he.symm ▸ hy), he⟩

/-- Read the coset modulo `H`. -/
def coset (H : AddSubgroup G) : Reading G where
  part := QuotientAddGroup.leftRel H
  balanced x y := (coset_ncard H x).trans (coset_ncard H y).symm

theorem coset_same (H : AddSubgroup G) (x y : G) :
    (coset H).part.same x y ↔ x - y ∈ H :=
  (Quotient.eq.symm.trans QuotientAddGroup.eq_iff_sub_mem)

theorem coset_cell_ncard (H : AddSubgroup G) (x : G) :
    ((coset H).part.cell x).ncard = Nat.card H := coset_ncard ..

theorem coset_count (H : AddSubgroup G) :
    (coset H).part.count = H.index := rfl

theorem coset_le {H K : AddSubgroup G} :
    coset H ≤ coset K ↔ K ≤ H := by
  constructor
  · intro h x hx
    have he : (coset K).part.same x 0 := (coset_same ..).mpr (by rwa [sub_zero])
    simpa only [sub_zero] using (coset_same H x 0).mp (h he)
  · intro h x y e
    exact (coset_same ..).mpr (h ((coset_same ..).mp e))

end
end OAI.NumberTheory.Langlands.Reading
