module

public import OAI.NumberTheory.Langlands.AG.ValEnv
import Mathlib.Tactic.Linarith

/-!
# A truncated metrical reading
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Link

open AG
variable {k : Type} [CommRing k] (A : ValEnv k)

open Classical in
/-- Read a scalar with coefficient r through cap d. -/
def trill (r d : ℝ) (x : A.R) :=
  if x = 0 then d else min d (r * A.val (A.ι x))

namespace trill

lemma zero (r d : ℝ) : trill A r d 0 = d := by simp [trill]

variable {r d : ℝ} {x y : A.R}

lemma ne (hx : x ≠ 0) : trill A r d x = min d (r * A.val (A.ι x)) :=
  ite_eq_right hx

lemma cap (r d x) : trill A r d x ≤ d := by
  by_cases hx : x = 0
  · rw [hx,zero]
  rw [ne A hx]; exact min_le_left ..

lemma nonneg (hr : 0 ≤ r) (hd : 0 ≤ d) (x) : 0 ≤ trill A r d x := by
  by_cases hx : x = 0
  · rwa [hx,zero]
  rw [ne A hx]
  exact le_min hd (mul_nonneg hr (A.val_nonneg (mt A.ι_eq_zero.mp hx)))

lemma unit (hx : IsUnit x) : trill A r d x = min d 0 := by
  rw [ne A hx.ne_zero,A.val_isUnit hx,mul_zero]

lemma mono (hr : 0 ≤ r) (h : x ∣ y) :
    trill A r d x ≤ trill A r d y := by
  by_cases e : y = 0
  · rw [e,zero]
    exact cap ..
  obtain ⟨z,rfl⟩ := h
  obtain ⟨nx,nz⟩ := mul_ne_zero_iff.mp e
  rw [ne A nx, ne A e, A.ι_mul,
    A.val_mul (mt A.ι_eq_zero.mp nx) (mt A.ι_eq_zero.mp nz)]
  exact min_le_min le_rfl (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (A.val_nonneg (mt A.ι_eq_zero.mp nz))) hr)

lemma eq_of_deep (hr : 0 ≤ r)
    (high : x = y ∨ d ≤ r * A.val (A.ι (y - x))) :
    trill A r d x = trill A r d y := by
  by_cases e : x = y
  · rw [e]
  have : d ≤ trill A r d (y - x) := by
    rw [ne A (sub_ne_zero.mpr (Ne.symm e))]
    exact le_min le_rfl (high.resolve_left e)
  apply le_antisymm
  · rcases ValuationRing.dvd_total x (y - x) with h|h
    · exact mono A hr ((dvd_sub_left (dvd_refl _)).mp h)
    · exact (cap ..).trans (this.trans (mono A hr
        ((dvd_sub_left h).mp (dvd_refl _))))
  · rcases ValuationRing.dvd_total y (y - x) with h|h
    · exact mono A hr ((dvd_sub_right (dvd_refl _)).mp h)
    · exact (cap ..).trans (this.trans (mono A hr
        ((dvd_sub_right h).mp (dvd_refl _))))

lemma shorter {a : ℝ} (h : a ≤ d) : min a (trill A r d x) = trill A r a x := by
  simp only [trill]; split
  · exact min_eq_left h
  · rw [← min_assoc,min_eq_left h]

lemma scale {c} (hc : 0 ≤ c) :
    trill A (c*r) (c*d) x = c * trill A r d x := by
  simp only [trill]; split
  · rfl
  · rw [mul_assoc,mul_min_of_nonneg _ _ hc]

lemma mul_left (hx : x ≠ 0) :
    trill A r d (x*y) =
      r * A.val (A.ι x) + trill A r (d-r * A.val (A.ι x)) y := by
  rcases eq_or_ne y 0 with rfl|hy
  · rw [mul_zero,zero,zero,add_sub_cancel]
  rw [ne A hy, ne A (mul_ne_zero hx hy), A.ι_mul,
    A.val_mul (mt A.ι_eq_zero.mp hx) (mt A.ι_eq_zero.mp hy), mul_add, add_min, add_sub_cancel]

lemma positive (h : 0 < trill A r d x) : ¬ IsUnit x := by
  intro u
  rw [unit A u] at h
  exact h.not_ge (min_le_right ..)

end trill
end OAI.NumberTheory.Langlands.LatticeModifications.Link
