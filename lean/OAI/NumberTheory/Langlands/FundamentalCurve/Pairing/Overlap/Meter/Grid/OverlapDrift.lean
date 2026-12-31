module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap.Meter.OverlapBasic

/-!
# Drift and the two tests for overlap

On dyadic squares the increment from the new corner differs from
the overlap interval length by lower order in the dyadic scale.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap

open Filter Topology

variable {L M : Type*} [Lattice L] [Lattice M]

namespace Meter.Grid

variable {m : Meter L} (g : m.Grid)

theorem iso (n x y) : m.gain (g.u n x) (g.u n y) = m.gain x y := by
  unfold gain
  rw [← g.sup, g.degree, g.degree]

/-- Normalized displacement. -/
def rate (x : L) (n : ℕ) := m.gain x (g.u n x) / 2^n

theorem anti (x) : Antitone (g.rate x) := by
  refine antitone_nat_of_succ_le (fun n => ?_)
  have h := m.triangle x (g.u n x) (g.u n (g.u n x))
  rw [g.iso] at h
  unfold rate
  rw [g.step, pow_succ, mul_comm, ← div_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

def drift : ℝ := ⨅ n, g.rate g.A n

theorem limit : Tendsto (g.rate g.A) atTop (𝓝 g.drift) :=
  tendsto_atTop_ciInf (g.anti _) ⟨0, by
    rintro _ ⟨n,rfl⟩
    exact div_nonneg (m.gain_nonneg ..) (by positivity)⟩

/-- Basepoint-independent drift lower bound. -/
theorem lower (x n) : g.drift ≤ g.rate x n := by
  have ht : Tendsto (fun j : ℕ =>
      (m.gain g.A x + m.gain x g.A) / 2^j + g.rate x n) atTop (𝓝 (0 + g.rate x n)) :=
    (tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))).add
      tendsto_const_nhds
  rw [zero_add] at ht
  refine le_of_tendsto_of_tendsto g.limit ht ?_
  filter_upwards [eventually_ge_atTop n] with j hj
  refine le_trans ?_ (add_le_add le_rfl (g.anti x hj))
  unfold rate
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have h := m.triangle x (g.u j x) (g.u j g.A)
  rw [g.iso] at h
  linarith [m.triangle g.A x (g.u j g.A)]

/-- The moving join also has normalized displacement tending to drift. -/
theorem limit_join :
    Tendsto (fun n => g.rate (g.A ⊔ g.C n) n) atTop (𝓝 g.drift) := by
  have ht := (g.limit.add g.limit).sub_const g.drift
  rw [add_sub_cancel_right] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun n => g.lower _ _) (fun n => ?_)
  refine le_sub_iff_add_le.mpr ((add_le_add le_rfl (g.lower (g.A ⊓ g.C n) n)).trans ?_)
  have h := m.submod g.A (g.C n) (g.u n g.A) (g.u n (g.C n))
  rw [g.gain_C] at h
  unfold rate
  rw [← add_div, ← add_div, g.sup, g.inf]
  exact div_le_div_of_nonneg_right h (by positivity)

/-- Normalized difference J−I vanishes. -/
theorem diff :
    Tendsto (fun n => g.J n / 2^n - g.I n / 2^n) atTop (𝓝 0) := by
  have ht := g.limit_join.sub g.limit
  rw [sub_self] at ht
  refine ht.congr (fun n => ?_)
  unfold rate J I
  rw [← sub_div, ← sub_div, m.corner_sub, g.sup]

end Meter.Grid
end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Overlap
