module

public import OAI.NumberTheory.Langlands.Search.Params
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Scale is smaller than any power
-/

namespace OAI.NumberTheory.Langlands.Search
open Filter Topology

public lemma B_atTop : Tendsto B atTop atTop := by
  simp_rw [show B = _ from funext B_eq]
  exact tendsto_pow_atTop_atTop_of_one_lt (by decide)

public lemma N_atTop : Tendsto N atTop atTop := by
  simp_rw [show N = _ from funext N_eq]
  exact (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2)).comp B_atTop

public lemma B_atTop' : Tendsto (fun n ↦ (B n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp B_atTop

public lemma N_atTop' : Tendsto (fun n ↦ (N n : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp N_atTop

public lemma B_small (k : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n ↦ (B n : ℝ) ^ k / (N n : ℝ) ^ r) atTop (𝓝 0) := by
  refine ((tendsto_pow_const_div_const_pow_of_one_lt k
    (Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hr)).comp B_atTop).congr ?_
  intro n
  rw [N_eq, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast_mul (by norm_num),
      mul_comm _ r, Real.rpow_mul_natCast (by norm_num)]
  rfl

namespace Setup

variable {I : Type} (d : Setup I)

public lemma scale_small (a : Ax d.g) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun w : d.Ω ↦ (d.cfg w).s a / (N (d.n w.2) : ℝ) ^ r) d.W.f (𝓝 0) := by
  intro s hs
  change ∀ᶠ w in d.W.f, _ ∈ s
  rw [d.eventually_W]
  refine Eventually.of_forall fun j => ?_
  simp only [Cfg.s, scale, cfg_j, Nat.cast_pow]
  exact ((B_small (10 * (j a + 1)) hr).comp d.n_top).eventually hs

public lemma delta_tendsto :
    Tendsto (fun w ↦ (d.cfg w).δ) d.W.f (𝓝 0) := by
  simpa only [Cfg.δ,Real.rpow_ofNat] using d.scale_small 0 (by norm_num : (0:ℝ) < 2)

end Setup

end OAI.NumberTheory.Langlands.Search
