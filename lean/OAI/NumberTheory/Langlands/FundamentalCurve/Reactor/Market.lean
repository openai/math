module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Surface
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Liquidity
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle MeasureTheory Filter Set Topology
open scoped ENNReal Matrix.Norms.Elementwise


def Book.down (X : Book) (U : Test₂) (t : ℝ) := X.put U (-t)

structure Valid (X : Book) (U : Test₂) : Prop where
  up : Flow (X.call U)
  down : Flow (X.down U)

lemma Valid.bill {X : Book} {U} (v : Valid X U) : Flow (X.bill U) :=
  v.up.add v.down

structure Market (σ : Bool) (Y : Book) : Prop where
  valid (U) : Valid Y U
  mean : ∃ p : Pay, Y.mean = ⇑p
  vanishes (U) : Tendsto (Y.bill U) atTop (𝓝 0)
  pos : liquid (Y.call (A σ)) ≠ ∞
  neg : liquid (Y.down (B σ)) ≠ ∞

lemma Flow.half {f : ℝ → ℝ} (hf : Flow f) : Flow (fun t => f (t/2)) :=
  ⟨hf.cont.comp (continuous_id.div_const _),fun _ => hf.nn _,
   fun _ _ h => hf.anti (by gcongr)⟩

lemma tranche_half {f : ℝ → ℝ} {p} (hp : 0 ≤ p) :
    tranche (fun t => f (t/2)) p = 2 * tranche f (p/2) := by
  unfold tranche
  rw [← intervalIntegral.integral_of_le hp,
    ← intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_comp_div] <;> norm_num

lemma Flow.finite_ceiling {f : ℝ → ℝ} (hf : Flow f) (h : liquid f ≠ ∞)
    {p} (hp : 0 ≤ p) : tranche f p ≤ (liquid f).toReal :=
  (hf.ceiling ENNReal.toReal_nonneg).mp (by rw [ENNReal.ofReal_toReal h]) _ hp

end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
