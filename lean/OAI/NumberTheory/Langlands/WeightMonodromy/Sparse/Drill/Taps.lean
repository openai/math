module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Drill.Descent

import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Request.PrimeDot

/-!
# Taps for a drill

Common taps for low layouts as specified in the interface.
High taps also take the full board depth at the distinguished place.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Drill

open Restr Incidence

variable (d : Drill)

def taps (v : d.r.V) := tap d.M v.val.p

open Classical in
def deep (v : d.r.V) := d.taps v + (if v = d.v then d.r.height d.v else 0)

theorem taps_nonneg : 0 ≤ d.taps := fun _ => tap_nonneg ..

open Classical in
theorem taps_le : d.taps ≤ d.deep := fun _ =>
  le_add_of_nonneg_right (ite_nonneg (d.r.height_pos d.v).le le_rfl)

theorem height_le : d.r.height d.v ≤ d.deep d.v := by
  rw [deep, ite_eq_left rfl]
  exact le_add_of_nonneg_left (d.taps_nonneg d.v)

theorem dot_taps : d.W.dot d.taps = ∑ p ∈ d.r.primes, tap d.M p :=
  d.r.dot_primes _

theorem dot_deep : d.W.dot d.deep = d.W.dot d.taps + 1 := by
  rw [World.dot]
  simp only [deep, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  rw [Request.height, mul_inv_cancel₀ (d.r.n_pos d.v).ne']
  rfl

namespace Valid

variable {d} (hd : d.Valid)

include hd

theorem affordable_taps : Affordable d.W d.T d.taps := by
  refine ⟨d.taps_nonneg, ?_⟩
  rw [d.dot_taps]
  exact (le_add_of_nonneg_right zero_le_one).trans (hd.size.tap_budget hd.T16 _)

theorem affordable_deep : Affordable d.W d.T d.deep := by
  refine ⟨d.taps_nonneg.trans d.taps_le, ?_⟩
  rw [d.dot_deep, d.dot_taps]
  exact hd.size.tap_budget hd.T16 _

theorem covers_taps (g) : d.R.Covers (d.low g).toSide d.high.toSide d.taps :=
  fun _ hv => hd.high_fits.tap d.h₀ g (hv.2.trans (mul_le_mul_of_nonneg_left
    hd.size.M_min (by norm_num)))

theorem covers_deep (g) : d.R.Covers (d.low g).toSide d.high.toSide d.deep :=
  fun v hv => (hd.covers_taps g v hv).trans (d.taps_le v)

end Valid

end OAI.NumberTheory.Langlands.WeightMonodromy.Sparse.Drill
