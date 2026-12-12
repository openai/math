module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UnitInterval
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# A graph in the upper half-plane whose edges have rational coordinate

We make a bouquet (more precisely, lots of edges between two nodes) for
approximating continuous functions by rational functions over the rationals.
It's constructed in such a way that one can just use real-variable Weierstrass
approximation. The idea: take an odd-degree root of t/(1-t) to produce
arbitrarily many arcs indexed by roots of unity. Use a local coordinate at i
to realize this picture in the upper half-plane.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Bubble

open scoped unitInterval
open Polynomial

/-- Graph for rational approximation. -/
structure Graph (m : ℕ) where
  z : C(Fin m × I, ℂ)
  start (j k) : z (j, 0) = z (k, 0)
  finish (j k) : z (j, 1) = z (k, 1)
  inj (t : I) (ht : t ≠ 0) (ht' : t ≠ 1) :
    Function.Injective (fun j ↦ z (j, t))
  upper (p) : 0 < (z p).im
  D : ℚ[X]
  eval_zero : D.eval 0 = 1
  good (p) : aeval (z p) D ≠ 0
  parametrized : ∃ q : ℚ[X], ∀ p, aeval (z p) q / aeval (z p) D = (p.2 : ℝ)

open Topology Filter

/-- A local coordinate near i scaled to invert on a given compact set. -/
private lemma zoom (K : Type) [TopologicalSpace K] [CompactSpace K] (y : C(K, ℂ)) :
    ∃ Y : ℚ[X], Y.eval 0 = 0 ∧ ∃ z : ℂ → ℂ, Continuous (z ∘ y) ∧
      ∀ p : K, 0 < (z (y p)).im ∧ aeval (z (y p)) Y = y p := by
  let i := Complex.I
  let f (x : ℂ) := (x * x) * x + x
  have fi : f i = 0 := by simp [f, i]
  have hf : HasStrictDerivAt f (-2) i := by
    have h := hasStrictDerivAt_id i
    convert! ((h.mul h).mul h).add h using 1
    norm_num [i, add_mul]
  have hn : (-2 : ℂ) ≠ 0 := by norm_num
  let g := HasStrictDerivAt.localInverse f (-2) i hf hn
  have e : g (f i) = i := (hf.eventually_left_inverse hn).self_of_nhds
  obtain ⟨_, s, hs, hgs⟩ := (hf.to_localInverse hn).hasStrictFDerivAt.exists_lipschitzOnWith
  have cg : ContinuousAt g (f i) := hgs.continuousOn.continuousAt hs
  have h : ∀ᶠ x in 𝓝 (0 : ℂ), ContinuousAt g x ∧ 0 < (g x).im ∧ f (g x) = x := by
    rw [← fi]
    have hi := (Complex.continuous_im.continuousAt.comp cg).tendsto.eventually
      (eventually_gt_nhds (show 0 < (g (f i)).im from by rw [e]; simp [i]))
    filter_upwards [eventually_eventually_nhds.mpr hs, hi, hf.eventually_right_inverse hn]
      with x hxs hxi hxe
    exact ⟨hgs.continuousOn.continuousAt hxs, hxi, hxe⟩
  obtain ⟨s', hs', os', zs'⟩ := mem_nhds_iff.mp h
  let k (r : ℝ) : C(K, ℂ) := ⟨_, continuous_const (y := (r : ℂ)) |>.mul y.continuous⟩
  have ck : Continuous k := ContinuousMap.continuous_of_continuous_uncurry _
    ((Complex.continuous_ofReal.comp continuous_fst).mul (y.continuous.comp continuous_snd))
  have kn : ∀ᶠ r in 𝓝 0, Set.MapsTo (k r) Set.univ s' :=
    ck.continuousAt.tendsto.eventually ((ContinuousMap.isOpen_setOfPred_mapsTo
      isCompact_univ os').mem_nhds (show Set.MapsTo (k 0) _ s' from by simp [k, Set.MapsTo, zs']))
  obtain ⟨ε, epos, he⟩ := Metric.mem_nhds_iff.mp kn
  obtain ⟨r, rpos, rlt⟩ := exists_rat_btwn epos
  have rn : (r : ℂ) ≠ 0 := by exact_mod_cast rpos.ne'
  have hr : Set.MapsTo (k r) Set.univ s' :=
    he (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos rpos]; exact rlt)
  have rs (p : K) : (r : ℂ) * y p ∈ s' := by simpa [k] using hr (Set.mem_univ p)
  refine ⟨C r⁻¹ * ((X * X) * X + X), by simp, fun t ↦ g (r * t), ?_, ?_⟩
  · exact continuous_iff_continuousAt.mpr fun p ↦ (hs' (rs p)).1.comp (f := fun x ↦ r * y x)
      (continuous_const.mul y.continuous).continuousAt
  · intro p
    refine ⟨(hs' (rs p)).2.1, ?_⟩
    simp only [map_mul, map_add, aeval_X, aeval_C, map_inv₀]
    change (r : ℂ)⁻¹ * f (g (r * y p)) = y p
    rw [(hs' (rs p)).2.2, inv_mul_cancel_left₀ rn]

private lemma edge (m n : ℕ) (hm : m ≤ n) (hn : Odd n) :
    ∃ y : C(Fin m × I, ℂ),
      (∀ j, y (j, 0) = 0) ∧ (∀ j, y (j, 1) = 1) ∧
      (∀ t : I, t ≠ 0 → t ≠ 1 → Function.Injective (fun j ↦ y (j, t))) ∧
      ∀ p, y p ^ n + (1 - y p) ^ n ≠ 0 ∧
        y p ^ n / (y p ^ n + (1 - y p) ^ n) = (p.2 : ℝ) := by
  have nn : n ≠ 0 := hn.pos.ne'
  obtain ⟨ζ, hz⟩ : ∃ ζ : ℂ, IsPrimitiveRoot ζ n := ⟨_, Complex.isPrimitiveRoot_exp n nn⟩
  let r (t : I) : ℂ := (((t : ℝ) ^ (n : ℝ)⁻¹ : ℝ) : ℂ)
  have cr : Continuous r := Complex.continuous_ofReal.comp
    (continuous_subtype_val.rpow_const (fun _ ↦ .inr (by positivity)))
  have hr (t : I) : r t ^ n = (t : ℝ) := by
    dsimp only [r]
    rw [← Complex.ofReal_pow, Real.rpow_inv_natCast_pow t.property.1 nn]
  have rn (t : I) (ht : t ≠ 0) : r t ≠ 0 := fun h ↦ ht <| Subtype.ext <| by
    have := hr t
    rw [h, zero_pow nn, ← Complex.ofReal_zero] at this
    exact Complex.ofReal_injective this.symm
  let v (p : Fin m × I) := r p.2 * ζ ^ p.1.val
  let u (p : Fin m × I) := r (unitInterval.symm p.2)
  have cv : Continuous v := (cr.comp continuous_snd).mul
    ((show Continuous (fun j : Fin m ↦ ζ ^ j.val) from continuous_of_discreteTopology).comp
      continuous_fst)
  have cu : Continuous u := cr.comp (unitInterval.continuous_symm.comp continuous_snd)
  have hv (p) : v p ^ n = (p.2 : ℝ) := by
    dsimp only [v]
    rw [mul_pow, hr, ← pow_mul, mul_comm _ n, pow_mul, hz.pow_eq_one, one_pow, mul_one]
  have huv (p) : v p ^ n + u p ^ n = 1 := by simp [hv, u, hr]
  have hnz (p) : v p + u p ≠ 0 := fun h ↦ zero_ne_one <| by
    rw [← huv p, eq_neg_of_add_eq_zero_left h, hn.neg_pow, neg_add_cancel]
  have rz : r 0 = 0 := by dsimp only [r]; simp [Real.zero_rpow, nn]
  let y : C(Fin m × I, ℂ) := ⟨_, cv.div (cv.add cu) hnz⟩
  have yy (p) : y p = v p / (v p + u p) := rfl
  refine ⟨y, fun j ↦ ?_, fun j ↦ ?_, ?_, ?_⟩
  · simp [yy, v, rz]
  · rw [yy, div_eq_iff (hnz _)]
    simp [u, rz]
  · intro t h₀ h₁ j k h
    have un : u (j, t) ≠ 0 := rn _ (by simpa)
    have vv : v (j, t) = v (k, t) := by
      change y (j, t) = y (k, t) at h
      rw [yy, yy, div_eq_div_iff (hnz _) (hnz _), show u (k, t) = u (j, t) from rfl] at h
      apply mul_right_cancel₀ un
      linear_combination h
    exact Fin.ext (hz.pow_inj (j.isLt.trans_le hm) (k.isLt.trans_le hm)
      (mul_left_cancel₀ (rn _ h₀) vv))
  · intro p
    have yy' : 1 - y p = u p / (v p + u p) := by
      rw [yy, one_sub_div (hnz _)]
      simp
    rw [yy', yy, div_pow, div_pow, ← add_div, huv, hv]
    exact ⟨div_ne_zero one_ne_zero (pow_ne_zero _ (hnz _)), by
      rw [div_div_div_cancel_right₀ (pow_ne_zero _ (hnz _)), div_one]⟩

lemma graph (m : ℕ) : Nonempty (Graph m) := by
  let n := 2 * m + 1
  have hn : n ≠ 0 := Nat.succ_ne_zero _
  obtain ⟨y, ys, yf, yi, ye⟩ := edge m n (by unfold n; omega) ⟨_, rfl⟩
  obtain ⟨Y, Y₀, z, cz, hz⟩ := zoom _ y
  let w : C(Fin m × I, ℂ) := ⟨z ∘ y, cz⟩
  let D := Y ^ n + (1 - Y) ^ n
  have wa (p) : aeval (w p) Y = y p := (hz p).2
  refine ⟨⟨w, ?_, ?_, ?_, fun p ↦ (hz p).1, D, ?_, ?_, ?_⟩⟩
  · exact fun j k ↦ congrArg z ((ys j).trans (ys k).symm)
  · exact fun j k ↦ congrArg z ((yf j).trans (yf k).symm)
  · intro t h₀ h₁ j k h
    change w (j, t) = w (k, t) at h
    apply yi t h₀ h₁
    simp only [← wa, h]
  · simp [D, Y₀, hn]
  · intro p
    simpa [D, wa] using (ye p).1
  · exact ⟨Y ^ n, fun p ↦ by simpa [D, wa] using (ye p).2⟩

end OAI.NumberTheory.Transcendence.MumfordTate.M.Bubble
