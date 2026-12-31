module

public import OAI.NumberTheory.Langlands.LatticeModifications.Convex
public import Mathlib.Analysis.Convex.Deriv

/-!
# Rank and derivatives

At an interior height the positive displacement rank bound is equivalent
to a bound for the actual left derivative of pressure.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Set

variable {α : Type*} [Lattice α] [Ranked α] [Lowers α] {e : ℝ → α}
  {s : Set ℝ} {t : ℝ}

lemma IsOfferPath.hasDerivWithinAt_gap (he : IsOfferPath e s) (g : α) (ht : t ∈ interior s) :
    HasDerivWithinAt (fun x ↦ gap (e x) g)
      (derivWithin (fun x ↦ gap (e x) g) (Iio t) t) (Iio t) t :=
  (he.convexOn_gap g).hasDerivWithinAt_leftDeriv_of_mem_interior ht

/-- Positive displacement rank really is left derivative (`force:clip`). -/
lemma IsOfferPath.leftDeriv_le_iff (he : IsOfferPath e s) {g : α}
    (ht : t ∈ interior s) {b : ℝ} :
    derivWithin (fun x ↦ gap (e x) g) (Iio t) t ≤ b ↔ TailLE (e t) g b := by
  have hc := he.convexOn_gap g
  have ht' := interior_subset ht
  constructor
  · intro h u hu
    have hut : t - u < t := sub_lt_self _ hu
    have hb := (hc.slope_le_leftDeriv_of_mem_interior (he.isLower hut.le ht') ht hut).trans h
    rw [slope_def_field, he.gap_sub _ ht' hut.le, sub_sub_cancel] at hb
    exact (div_le_iff₀' hu).mp hb
  · intro h
    rw [hc.leftDeriv_eq_sSup_slope_of_mem_interior ht]
    apply csSup_le
    · rw [image_nonempty]
      obtain ⟨u, hu⟩ := exists_lt t
      exact ⟨_, he.isLower hu.le ht', hu⟩
    · rintro _ ⟨u, ⟨_, hu : u < t⟩, rfl⟩
      rw [slope_comm, slope_def_field, he.gap_sub _ ht' hu.le]
      exact (div_le_iff₀' (sub_pos.mpr hu)).mpr (h _ (sub_pos.mpr hu))

lemma IsOfferPath.secant_le (he : IsOfferPath e s) (g : α) (ht : t ∈ interior s)
    {a : ℝ} (ha : 0 < a) :
    gap (e t) g - gap (e (t - a)) g ≤
      a * derivWithin (fun x ↦ gap (e x) g) (Iio t) t := by
  rw [he.gap_sub _ (interior_subset ht) (sub_le_self _ ha.le), sub_sub_cancel]
  exact (he.leftDeriv_le_iff ht).mp le_rfl a ha

end OAI.NumberTheory.Langlands.LatticeModifications
