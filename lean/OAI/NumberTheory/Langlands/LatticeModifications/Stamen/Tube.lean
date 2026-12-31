module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plate
public import Mathlib.Algebra.Order.Pi
import Mathlib.Tactic.Linarith

/-!
# Assaying a tube of home widths

To manage constants in gated tests, instead of restricting to a
bounded set of home widths, one can allow its translation by the
nonnegative ray as well. An assay with height `x` on that ray can
then cross a home width `w` with `w + x • H` large in any desired
threshold. This last width compares within a factor of two to a
width on the ray itself.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open PIT

def Tube (b : ℚ) (w H : Qty) : Prop :=
  ∃ r : ℚ, 0 ≤ r ∧ (r-b) • H ≤ w ∧ w ≤ (r+b) • H

variable {b : ℚ} {w H : Qty}

private theorem ray (h : 0 ≤ H) {s t : ℚ} (l : s ≤ t) : s • H ≤ t • H :=
  fun i => mul_le_mul_of_nonneg_right l (h i)

theorem tube (l : -(b • H) ≤ w) (u : w ≤ b • H) : Tube b w H :=
  ⟨0, le_refl _, by simpa, by simpa⟩

namespace Tube
variable (t : Tube b w H) (h : 0 ≤ H)
include t h

theorem mono {c} (hc : b ≤ c) : Tube c w H := by
  obtain ⟨r,r0,l,u⟩ := t
  exact ⟨r, r0, (ray h (sub_le_sub_left hc r)).trans l, u.trans (ray h (by gcongr))⟩

theorem lower : -(b • H) ≤ w := by
  obtain ⟨r,r0,l,_⟩ := t
  rw [← neg_smul]
  exact (ray h (by linarith only [r0])).trans l

theorem starts (x : ℚ) : (x-b) • H ≤ w + x • H := by
  rw [sub_smul, sub_eq_neg_add]
  exact add_le_add (t.lower h) le_rfl

/-- Assay width is below an exact ray width (even with a margin)
and at least half of it. -/
theorem sandwich {x : ℚ} (hb : 0 ≤ b) (hx : 3*b < x) :
    ∃ z : ℚ, x ≤ z ∧
      (z/2) • H ≤ w + x • H ∧
      w + x • H + ((x-3*b)/2) • H ≤ z • H := by
  obtain ⟨r,r0,l,u⟩ := t
  refine ⟨r+b + x + (x-3*b)/2, by linarith, ?_, ?_⟩
  · refine le_trans ?_ (add_le_add l le_rfl)
    rw [← add_smul]
    exact ray h (by linarith)
  · rw [add_smul (_+x), add_smul (_+b)]
    exact add_le_add (add_le_add u le_rfl) le_rfl

end Tube
end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
