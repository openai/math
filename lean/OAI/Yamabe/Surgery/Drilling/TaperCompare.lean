module

public import OAI.Yamabe.Surgery.Drilling.TaperInterpolation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace OAI

/-!
# Comparing profile germs

Every taper germ (at positive radius) compares to one in the fixed family
R=1 by an elementary radial reparametrization and two angular rescalings.
Either the scaling is favorable for curvature cost, or the model germ is
the nonnegative scalar curvature cigar.

This file is just functions of real variables. The geometry file interprets
`Comparison` as a local homothety.
-/

noncomputable section
namespace Yamabe.Surgery.Drilling.Taper.Profiles

open Set Real Filter Topology
open scoped ContDiff

@[expose] public def weight (R t r : ℝ) : ℝ := axial R t r * torusScale R t r ^ 2

public theorem weight_lower {R : ℝ} (hR : 1 ≤ R) (t r : ℝ) :
    exp (-2*R) ≤ weight R t r := by
  calc
    exp (-2*R) = exp (-R)^2 := by rw [show -2*R = -R + -R by ring, exp_add, sq]
    _ ≤ torusScale R t r ^ 2 := by gcongr; exact (torusScale_mem hR t r).1
    _ ≤ weight R t r := le_mul_of_one_le_left (sq_nonneg _) (axial_mem ..).1

/-- A germ comparison with `R=1`. The last field gives:
* radial line element agrees with z times the model radial line element at g(x);
* torus matrix agrees with d times the model torus matrix;
* blends agree and so do meridian lengths (either radius was unchanged, or
  both lengths are 1 by cigar collar).

Scaling angular coordinates by z and z/d thus matches metrics up to z.
-/
public structure Comparison (R t r t' z d : ℝ) (g : ℝ → ℝ) : Prop where
  scale_pos : 0 < z
  torus_pos : 0 < d
  smooth : ContDiff ℝ ∞ g
  deriv_pos : 0 < deriv g r
  radius : g r ∈ Ioc 0 10
  near : ∀ᶠ x in 𝓝 r,
    axial R t x = z * (axial 1 t' (g x) * deriv g x) ∧
    torusScale R t x = d * torusScale 1 t' (g x) ∧
    blend t x = blend t' (g x) ∧
    (x = g x ∨ (blend t x = 1 ∧ 3/5 ≤ x ∧ 3/5 ≤ g x))

@[expose] public def CanCompare (C R t r : ℝ) : Prop :=
  ∃ (t' z d : ℝ) (g : ℝ → ℝ), Comparison R t r t' z d g ∧
    ((t' = 1 ∧ g r ≤ 1) ∨ weight R t r ≤ C * exp (-2*R) * z^4)

variable {C R t r : ℝ}

-- Stage 1 (interpolating to the thin cigar), and unchanged part thereafter.

private theorem beforeStretch (hR : 1 ≤ R) (h : 3*t ≤ 1 ∨ 4 ≤ r) :
    axial R t r = 1 ∧ torusScale R t r = exp (-R) := by
  rcases h with h|h
  · simp [axial, stretchTime_zero h, torusScale, expansionTime_zero (show 3*t ≤ 2 by linarith)]
  · exact ⟨by simp [axial, bump_outer h], torusScale_outer hR (by linarith)⟩

private theorem outer (hC : 1 ≤ C) (hR : 1 ≤ R) (hr : r ∈ Ioc 0 10)
    (h : 3*t ≤ 1 ∨ 4 < r) : CanCompare C R t r := by
  have he : ∀ᶠ x in 𝓝 r, 3*t ≤ 1 ∨ 4 ≤ x := by
    rcases h with h|h
    · exact Eventually.of_forall (fun _ ↦ Or.inl h)
    · filter_upwards [le_mem_nhds h] with x hx using Or.inr hx
  refine ⟨t, 1, exp (-R) / exp (-1), id,
    ⟨one_pos, by positivity, contDiff_id, by simp, hr, ?_⟩, Or.inr ?_⟩
  · filter_upwards [he] with x hx
    obtain ⟨ha,hb⟩ := beforeStretch hR hx
    obtain ⟨ha',hb'⟩ := beforeStretch (R:=1) le_rfl hx
    simp only [id_eq, ha, hb, ha', hb', deriv_id, mul_one,
      div_mul_cancel₀ _ (exp_pos _).ne', true_and, true_or]
  · obtain ⟨ha,hb⟩ := beforeStretch hR he.self_of_nhds
    rw [weight, ha, hb, one_mul, one_pow, mul_one,
      show -2*R = -R + -R by ring, exp_add, ← sq]
    exact le_mul_of_one_le_left (sq_nonneg _) hC

-- Thin cigar or flat part of cylinder: compare with the final cigar.

private theorem primitive (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ g r = 1 ∧ ∀ x, deriv g x = f x := by
  let g := fun x ↦ 1 + ∫ y in r..x, f y
  have hd (x : ℝ) : HasDerivAt g (f x) x :=
    (intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable _ _)
      (hf.continuous.stronglyMeasurableAtFilter _ _) hf.continuous.continuousAt).const_add _
  have he : deriv g = f := funext (fun x ↦ (hd x).deriv)
  refine ⟨g, contDiff_infty_iff_deriv.mpr ⟨fun x ↦ (hd x).differentiableAt, he.symm ▸ hf⟩,
    by simp [g], congrFun he⟩

private theorem innerRadius (R t : ℝ) (hr : 0 < r) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ g r ∈ Ioc 0 1 ∧
      ∀ᶠ x in 𝓝 r, deriv g x = axial R t x ∧ (x = g x ∨ (3/5 ≤ x ∧ 3/5 ≤ g x)) := by
  rcases le_total r 1 with h|h
  · refine ⟨id, contDiff_id, ⟨hr,h⟩, ?_⟩
    filter_upwards [ge_mem_nhds (show r < 2 by linarith)] with x hx
    exact ⟨by simp [axial, bump_inner hx], Or.inl rfl⟩
  · have hc : ContDiff ℝ ∞ (axial R t) :=
      (axial_smooth R).comp (contDiff_const.prodMk contDiff_id)
    obtain ⟨g,hg,hgr,hd⟩ := primitive _ hc r
    refine ⟨g,hg, by rw [hgr]; exact ⟨one_pos,le_rfl⟩, ?_⟩
    filter_upwards [le_mem_nhds (show 3/5 < r by linarith),
      hg.continuous.continuousAt.eventually
        (le_mem_nhds (show 3/5 < g r by rw [hgr]; norm_num))]
      with x hx hx'
    exact ⟨hd x, Or.inr ⟨hx,hx'⟩⟩

private theorem idle (hR : 1 ≤ R) (h : 3*t ≤ 2 ∨ r ∉ Icc 2.5 3.5) :
    ∀ᶠ x in 𝓝 r, torusScale R t x = torusScale R t r := by
  rcases h with h|h
  · exact Eventually.of_forall (fun x ↦ by simp [torusScale, expansionTime_zero h])
  have hor : r < 2.5 ∨ 3.5 < r := by
    by_contra! hh
    exact h hh
  rcases hor with h|h
  · filter_upwards [ge_mem_nhds h] with x hx
    rw [torusScale_inner hR hx, torusScale_inner hR h.le]
  · filter_upwards [le_mem_nhds h] with x hx
    rw [torusScale_outer hR hx, torusScale_outer hR h.le]

private theorem inner (hR : 1 ≤ R) (hr : 0 < r) (hr' : r ≤ 4)
    (ht : 1 ≤ 3*t) (h : 3*t ≤ 2 ∨ r ∉ Icc 2.5 3.5) : CanCompare C R t r := by
  obtain ⟨g,hg,hgr,hnear⟩ := innerRadius R t hr
  have hd : 0 < deriv g r := by
    rw [hnear.self_of_nhds.1]
    exact lt_of_lt_of_le one_pos (axial_mem ..).1
  refine ⟨1, 1, torusScale R t r, g,
    ⟨one_pos, torusScale_pos .., hg, hd, ⟨hgr.1, hgr.2.trans (by norm_num)⟩, ?_⟩,
    Or.inl ⟨rfl,hgr.2⟩⟩
  filter_upwards [hnear, idle hR h, ge_mem_nhds (show r < 5 by linarith),
    hg.continuous.continuousAt.eventually (ge_mem_nhds (show g r < 2 by linarith [hgr.2]))]
    with x hx hs hx5 hx'
  change g x ≤ 2 at hx'
  have hax : axial 1 1 (g x) = 1 := by simp [axial, bump_inner hx']
  obtain ⟨hf,_,hth⟩ := phases_one (t:=1) le_rfl
  have hsi : torusScale 1 1 (g x) = 1 := by
    rw [torusScale_inner le_rfl (by linarith), hth]
    norm_num
  rw [hx.1, hax, hsi, hs, one_mul, one_mul, mul_one, blend_inner hx5,
    blend_inner (show g x ≤ 5 by linarith), cigarTime_one ht, hf]
  exact ⟨rfl,rfl,rfl,hx.2.imp_right (fun hh ↦ ⟨rfl,hh⟩)⟩

-- Active taper: match a rescaled germ in the R=1 stretched cylinder.

private theorem smoothClip_left {y : ℝ} (h : 1/4 ≤ R-y) : smoothClip R y = smoothPosPart y := by
  rw [smoothClip, smoothPosPart_linear h]; ring

private theorem smoothClip_right {y : ℝ} (h : 1/4 ≤ y) : smoothClip R y = R - smoothPosPart
    (R-y) := by
  rw [smoothClip, smoothPosPart_linear h]; ring

private theorem smoothClip_linear {y : ℝ} (h : 1/4 ≤ y) (h' : 1/4 ≤ R-y) :
    smoothClip R y = y := by rw [smoothClip_left h', smoothPosPart_linear h]

private theorem smoothClip_match (hR : 1 ≤ R) {y : ℝ} (hy : y ∈ Icc 0 R) :
    ∃ y' ∈ Icc (0:ℝ) 1, ∃ k : ℝ, ∀ w ∈ Icc (-1/4:ℝ) (1/4),
      smoothClip R (y+w) = k + smoothClip 1 (y'+w) := by
  rcases le_total y (1/2) with h|h
  · refine ⟨y, ⟨hy.1, by linarith⟩, 0, ?_⟩
    rintro w ⟨hw,hw'⟩
    rw [smoothClip_left (by linarith), smoothClip_left (by linarith), zero_add]
  rcases le_total (R-y) (1/2) with h'|h'
  · refine ⟨1-(R-y), ⟨by linarith, by linarith [hy.2]⟩, R-1, ?_⟩
    rintro w ⟨hw,hw'⟩
    rw [smoothClip_right (by linarith), smoothClip_right (by linarith),
      show 1-(1-(R-y)+w) = R-(y+w) by ring]
    ring
  · refine ⟨1/2, ⟨by norm_num, by norm_num⟩, y-1/2, ?_⟩
    rintro w ⟨hw,hw'⟩
    rw [smoothClip_linear (by linarith) (by linarith), smoothClip_linear (by linarith) (by linarith)]
    ring

private theorem torusScale_match (hR : 1 ≤ R) (t : ℝ) (hr : r ∈ Icc 2.5 3.5) :
    ∃ (d : ℝ) (g : ℝ → ℝ), 0 < d ∧ ContDiff ℝ ∞ g ∧
      g r ∈ Icc 2.5 3.5 ∧ (∀ x, deriv g x = R) ∧
      ∀ᶠ x in 𝓝 r, torusScale R t x = d * torusScale 1 t (g x) := by
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have hy : logCoord R r ∈ Icc 0 R :=
    ⟨mul_nonneg hR0 (sub_nonneg.mpr hr.2), mul_le_of_le_one_right hR0 (by linarith [hr.1])⟩
  obtain ⟨y',hy',k,hk⟩ := smoothClip_match hR hy
  let g := fun x ↦ (3.5-y') + R*(x-r)
  refine ⟨exp (1-R + expansionTime t*k), g, exp_pos _, by unfold g; fun_prop, ?_, ?_, ?_⟩
  · simp only [g, sub_self, mul_zero, add_zero]
    exact ⟨by linarith [hy'.2], by linarith [hy'.1]⟩
  · intro x
    have hd := (((hasDerivAt_id' x).sub_const r).const_mul R).const_add (3.5-y')
    simpa only [mul_one] using hd.deriv
  · have he : ∀ᶠ x in 𝓝 r, R*(r-x) ∈ Icc (-1/4:ℝ) (1/4) := by
      exact (show ContinuousAt (fun x ↦ R*(r-x)) r by fun_prop).eventually
        (Icc_mem_nhds (by norm_num) (by norm_num))
    filter_upwards [he] with x hx
    have he₁ : logCoord R x = logCoord R r + R*(r-x) := by unfold logCoord; ring
    have he₂ : logCoord 1 (g x) = y' + R*(r-x) := by unfold logCoord g; ring
    rw [torusScale, torusScale, he₁, he₂, hk _ hx, ← exp_add]
    congr 1
    ring

private def len (R : ℝ) : ℝ := 1 + exp (0.75*R)

private theorem len_pos (R : ℝ) : 0 < len R := by unfold len; positivity

private theorem plateau (R : ℝ) (ht : 2 ≤ 3*t) (hr : r ∈ Icc 2.25 3.75) :
    axial R t r = len R ∧ blend t r = 1 :=
  ⟨by rw [axial, bump_one hr, stretchTime_one ht, mul_one, one_mul]; rfl,
   by rw [blend_inner (hr.2.trans (by norm_num)), cigarTime_one (by linarith)]⟩

private theorem active_bound (hR : 1 ≤ R)
    (hC : 6144 * len 1 ^ 4 ≤ C) :
    weight R t r ≤ C * exp (-2*R) * (len R / (len 1 * R))^4 := by
  have hp := len_pos R
  have hp' := len_pos 1
  have hR0 : 0 < R := by linarith
  have ha : weight R t r ≤ len R := by
    unfold weight
    have hsq : torusScale R t r ^ 2 ≤ 1 := pow_le_one₀ (torusScale_pos ..).le (torusScale_mem hR ..).2
    exact (mul_le_mul_of_nonneg_right (axial_mem ..).2 (sq_nonneg _)).trans
      (mul_le_of_le_one_right hp.le hsq)
  apply ha.trans
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  have hpow : R^4 ≤ 6144 * exp (R/4) := by
    have h := pow_div_factorial_le_exp (R/4) (by positivity) 4
    norm_num [Nat.factorial] at h
    linarith only [h]
  have he : exp (R/4) ≤ exp (-2*R) * len R ^ 3 := by
    rw [show R/4 = -2*R + (3:ℕ)* (0.75*R) by push_cast; ring,
      exp_add, exp_nat_mul]
    gcongr
    exact le_add_of_nonneg_left zero_le_one
  calc
    len R * (len 1 * R)^4 = len R * len 1 ^ 4 * R ^ 4 := by ring
    _ ≤ len R * len 1 ^ 4 * (6144 * (exp (-2*R) * len R ^ 3)) := by
      gcongr
      exact hpow.trans (mul_le_mul_of_nonneg_left he (by norm_num))
    _ = (6144 * len 1 ^ 4) * exp (-2*R) * len R ^ 4 := by ring
    _ ≤ _ := by gcongr

private theorem plateau_near (hr : r ∈ Icc 2.5 3.5) :
    ∀ᶠ x in 𝓝 r, x ∈ Icc 2.25 3.75 :=
  Icc_mem_nhds (by linarith [hr.1]) (by linarith [hr.2])

private theorem active (hC : 6144 * len 1 ^ 4 ≤ C) (hR : 1 ≤ R)
    (ht : 2 ≤ 3*t) (hr : r ∈ Icc 2.5 3.5) :
    CanCompare C R t r := by
  obtain ⟨d,g,hd,hg,hgr,hder,hsize⟩ := torusScale_match hR t hr
  have hR0 : 0 < R := by linarith
  have hp := mul_pos (len_pos 1) hR0
  refine ⟨t, len R / (len 1 * R), d, g, ⟨div_pos (len_pos _) hp, hd, hg,
    by rw [hder]; exact hR0, ⟨by linarith [hgr.1], by linarith [hgr.2]⟩, ?_⟩,
    Or.inr (active_bound hR hC)⟩
  filter_upwards [hsize, plateau_near hr,
    hg.continuous.continuousAt.eventually (plateau_near hgr)] with x hs hx hx'
  obtain ⟨ha,hb⟩ := plateau R ht hx
  obtain ⟨ha',hb'⟩ := plateau 1 ht hx'
  exact ⟨by rw [ha, ha', hder, div_mul_cancel₀ _ hp.ne'], hs, hb.trans hb'.symm,
    Or.inr ⟨hb, by linarith [hx.1], by linarith [hx'.1]⟩⟩

public theorem exists_comparison :
    ∃ C : ℝ, 0 < C ∧ ∀ R, 1 ≤ R → ∀ t, ∀ r ∈ Ioc (0:ℝ) 10, CanCompare C R t r := by
  refine ⟨max 1 (6144 * len 1 ^ 4), one_pos.trans_le (le_max_left ..), ?_⟩
  intro R hR t r hr
  by_cases h : 3*t ≤ 1 ∨ 4 < r
  · exact outer (le_max_left ..) hR hr h
  push Not at h
  by_cases h' : 3*t ≤ 2 ∨ r ∉ Icc 2.5 3.5
  · exact inner hR hr.1 h.2 h.1.le h'
  push Not at h'
  exact active (le_max_right ..) hR h'.1.le h'.2

end Yamabe.Surgery.Drilling.Taper.Profiles

end

end OAI
