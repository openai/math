module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.Couplings.Uniformity
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.Couplings.ComplementaryBounds
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.Couplings.BinaryExpansion
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.UniformEstimate
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Dimension
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.UnitaryInvariance

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue

/-!
# Uniform convergence of generator volumes

We combine the bounds for complementary sectors with the nonarchimedean
diagonalization to obtain an estimate uniform in the choice of generators.

Nonarchimedean analogue of
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.UniformLimit`,
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.Complement`,
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.UniformEstimate`.
-/

public section

open Filter

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace TensorBound

open Cross
variable [HasFullValueGroup]

private lemma rowCount_mul_logCost_le_total_add {m : PortLayout} {X Y : Type} [Fintype X] [Fintype Y] {a d h : ℝ}
    (x : ValuedDualFrame m (X ⊕ Y) a) (hd : Fintype.card (X ⊕ Y) ≤ d) (b : ValuedVolumeData)
    (hp : 0 < h) (hc : breeze m h ≤ b.t) :
    (Fintype.card X : ℝ) * (led x.gen).feeₚ b h ≤
      (led x.gen).totalₚ b + 8 * d * (a + m.rad + b.t) := by
  let D : ℝ := Fintype.card (X ⊕ Y)
  let extra := (far m h - h) * Real.log D
  let back := (Fintype.card Y : ℝ) * (trail x.flip.gen).feeₚ b.flip h
  -- Use complementary bound with both hubs at h, applied to the flipped pair of frames.
  have rev : (Fintype.card X : ℝ) * (led x.gen).feeₚ b h ≤
      back + D * (4 * (a + m.rad) + extra) := by
    have j := complementaryₚ (x.flip.reindex (Equiv.sumComm Y X)) b.flip hp hp
    rw [ValuedVolumeData.flip_flip, Fintype.card_congr (Equiv.sumComm Y X)] at j
    exact j
  -- And with the first hub sent out to infinity.
  have fwd : back ≤
      (led x.gen).totalₚ b + D * (4 * (a + m.rad) + extra) :=
    ge_of_tendsto ((Gen.tends_totalₚ ..).add_const _)
      ((eventually_gt_atTop 0).mono (fun _ h_pos => complementaryₚ x b h_pos hp))
  have c : extra ≤ b.t := by
    unfold extra D
    rcases isEmpty_or_nonempty (X ⊕ Y) with _|_
    · rw [Fintype.card_eq_zero, Nat.cast_zero, Real.log_zero, mul_zero]; exact b.tpos.le
    exact (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by positivity) (Nat.cast_le.mpr x.gen.surj.dim_bound))
      (sub_nonneg.mpr (le_far ..))).trans hc
  have e : extra ≤ 4 * b.t := c.trans (by linarith [b.tpos])
  have nn := add_nonneg (add_nonneg x.nonneg m.rad_nonneg) b.tpos.le
  change D ≤ d at hd
  linarith only [rev, fwd, mul_le_mul_of_nonneg_right hd nn,
    mul_le_mul_of_nonneg_left e (by unfold D; positivity : 0 ≤ D)]

theorem uniformVolumeBound : UniformVolumeBound := by
  intro m X _ _ t K ht
  filter_upwards [Gen.uniform_normalization_bound X m (t*K) ht, eventually_gt_atTop 0,
    (tends_breeze m).eventually (gt_mem_nhds ht)] with h hu hp hc b et g em s hs a d hg
  subst m
  subst t
  obtain ⟨Y, _, x, hd, R, hR, e⟩ := hg.expandₚ s
  have h_normalized : (Fintype.card X : ℝ) * (g.dryₚ s).feeₚ b h ≤
      Fintype.card X * (g.dryₚ s).volₚ b + 8 * d * (a + g.portLayout.rad + b.t) := by
    have ef : (g.dryₚ s).feeₚ b h = (led x.gen).feeₚ b h :=
      Gen.fee_of_unitaryₚ _ _ _ hR e b h
    have ev : (g.dryₚ s).volₚ b = (led x.gen).volₚ b :=
      Gen.vol_of_unitaryₚ _ _ _ hR e b
    rw [ef, ev]
    exact rowCount_mul_logCost_le_total_add x hd b hp (le_of_lt hc)
  have h_normalization_error := mul_le_mul_of_nonneg_left (abs_le.mp (hu b g rfl s (by
    intro i
    rw [abs_mul, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left (hs i) ht.le))).2 (Nat.cast_nonneg (Fintype.card X))
  rw [Gen.totalₚ, g.vol_dryₚ s]
  linarith only [h_normalized, h_normalization_error, mul_le_mul_of_nonneg_right hg.card ht.le,
    mul_nonneg hg.size_nonneg ht.le,
    mul_nonneg hg.size_nonneg (add_nonneg hg.err_nonneg g.portLayout.rad_nonneg)]

end TensorBound
end OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace OAI.NumberTheory.Transcendence.PadicSchanuel
open OAI.NumberTheory.Transcendence.Schanuel.Presentation

theorem UniformVolumeTheory.holds : UniformVolumeTheory where
  uniform := TensorBound.uniformVolumeBound

end OAI.NumberTheory.Transcendence.PadicSchanuel
