module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Escape
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Marginal

/-! At far poses, a single time slice contributes. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Far

open Langlands

open _root_.MeasureTheory Filter Set Langlands.TimeGroup
open scoped ENNReal Pointwise

variable {G : Ground} [G.Places]

/-- Escaping primes on far data. -/
abbrev escape (G : Ground) [G.Places] : Filter G.Far := comap prime cofinite

theorem tendsto_prime : Tendsto prime (escape G) cofinite := tendsto_comap

theorem eventually_out {s t : Set G.Z} (hs : IsCompact s) (ht : IsCompact t) :
    ∀ᶠ f in escape G, ∀ a ∈ s, a / f.jump ∉ t := by
  filter_upwards [tendsto_prime.eventually (eventually_time_lt (ht.inv.mul hs))]
    with f h a ha k
  have m : f.jump ∈ t⁻¹ * s := by
    have := mul_mem_mul (inv_mem_inv.mpr k) ha
    simpa using this
  exact (lt_of_le_of_lt (le_abs_self _) (h _ m)).ne f.time

theorem duration_eq (f : G.Far) (a) :
    f.duration a = scale (a / f.jump) * Real.log f.prime.val := by
  have e : scale f.jump = f.prime.val := by
    rw [scale, f.time, Real.exp_log]
    exact_mod_cast f.prime.prop.pos
  rw [scale_div, e, duration, farWeight]
  ring

/-- Distinguished time slice. -/
def slice (f : G.Far) : Set G.Z := {d | d.1.toAdd = Real.log f.prime.val}

theorem measurable_slice (f : G.Far) : MeasurableSet f.slice :=
  (isClosed_eq continuous_fst.toAdd continuous_const).measurableSet

theorem slice_mass [G.Marginal] (f : G.Far) :
    G.contact f.pt f.slice = ENNReal.ofReal (Real.log f.prime.val) := by
  let P := Real.log f.prime.val
  have hp : 0 < P := log_prime_pos _
  let g := ({P} : Set ℝ).indicator (fun _ => (1 : ℝ≥0∞))
  have mg : Measurable g := measurable_const.indicator (measurableSet_singleton _)
  have v (x : ℝ) (hx : x ≤ 0) : g x = 0 :=
    indicator_of_notMem (show x ∉ ({P} : Set ℝ) from (hx.trans_lt hp).ne) _
  have e : G.contact f.pt f.slice = ∫⁻ d, g d.1.toAdd ∂G.contact f.pt := by
    have k (d : G.Z) : g d.1.toAdd = f.slice.indicator (fun _ => 1) d := rfl
    simp_rw [k]
    rw [lintegral_indicator f.measurable_slice, setLIntegral_const, one_mul]
  rw [e, Marginal.finite mg v f.label, tsum_eq_single (1 : ℤ)]
  · simp [g, P]
  · intro n hn
    have hne : n * P ≠ P := by
      intro h
      have : (n : ℝ) = 1 := mul_right_cancel₀ hp.ne' (h.trans (one_mul _).symm)
      exact hn (by exact_mod_cast this)
    change _ * g (n * P) = 0
    simp [g, hne]

theorem mem_slice_iff (f : G.Far) (d) :
    d ∈ f.slice ↔ (f.jump⁻¹ * d).1.toAdd = 0 := by
  simp [slice, f.time, neg_add_eq_sub, sub_eq_zero]

theorem fixes_rel (f : G.Far) {d} (h : d • f.pt = f.pt) :
    (f.jump⁻¹ * d) • f.pt = f.pt := by
  rw [mul_smul, h, inv_smul_eq_iff]
  exact f.fixes.symm

theorem eventually_slice [G.OrbitRules] {s t : Set G.Z} (hs : IsCompact s) (ht : IsCompact t) :
    ∀ᶠ f in escape G, ∀ a ∈ s, ∀ d, d • f.pt = f.pt → a / f.jump * d ∈ t → d ∈ f.slice := by
  filter_upwards [tendsto_prime.eventually (eventually_time_zero (hs.inv.mul ht))]
    with f h a ha d hd k
  have m := mul_mem_mul (inv_mem_inv.mpr ha) k
  rw [div_eq_mul_inv, mul_assoc, inv_mul_cancel_left] at m
  exact (mem_slice_iff f d).mpr (h _ f.label _ m (f.fixes_rel hd))

end OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Far
