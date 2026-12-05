module

public import OAI.Yamabe.TorusCap.Flux.Functional
public import OAI.Yamabe.TorusCap.FullTrace.Identities
public import OAI.Yamabe.TorusCap.TraceInterface
import OAI.Yamabe.TorusCap.LowModeAnalysis.Displace

namespace OAI

/-!
# Estimating the total boundary flux

Main comparison argument for the total boundary flux, based on identities
proved in `Functional`. The file `Estimate` will use these results to deduce
the per-sector bounds.
-/

public section
noncomputable section

namespace Yamabe.TorusCap.Flux.SpectralBounds

open Manifolds Monopole MeasureTheory
open scoped RealInnerProductSpace Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

/-! Low-mode/hard splitting lemmas. -/

section Core

open TangentialTrace

theorem energy_zero (t : TorusAngles) (u : TangentialTrace) : energyB t u 0 = 0 := by
  simpa using energy_smul t u 0 0

theorem energy_add' (t : TorusAngles) (u v w : TangentialTrace) :
    energyB t (u + v) w = energyB t u w + energyB t v w := by
  rw [energy_symm, energy_add, energy_symm t w u, energy_symm t w v]

theorem energy_smul' (t : TorusAngles) (a : ℝ) (u v : TangentialTrace) :
    energyB t (a • u) v = a * energyB t u v := by
  rw [energy_symm, energy_smul, energy_symm]

/-- Decomposition when `s` is soft and `d` hard, possibly for a *different* center. -/
theorem energy_lowMode_split (t : TorusAngles) {r : TorusAngles} {s d : TangentialTrace}
    (hs : projection r .low s = s) (hd : projection r .low d = 0) :
    energyB t (s + d) (s + d) = energyB t s s + energyB t d d := by
  have h : energyB t s d = 0 := by rw [← hs, energyB_projection_lowMode, hd, energy_zero]
  rw [energy_add, energy_add', energy_add', energy_symm t d s, h, add_zero, zero_add]

theorem energy_of_lowMode (t : TorusAngles) {s : TangentialTrace} (hs : projection t .low s = s)
    (u : TangentialTrace) :
    energyB t s u = 0 := by
  rw [← hs]
  simp [energyB, boundaryHessian_projection_lowMode]

theorem integral_grad_zero {r : TorusAngles} {s d : TangentialTrace}
    (hs : Parallel r s) (hd : projection r .low d = 0) :
    ∫ y, ⟪grad tri (s y), d y⟫ = 0 := by
  obtain ⟨z, hz, h⟩ := grad_parallel hs
  simp_rw [h]
  rw [← (projection_lowMode_eq_self_iff ..).mpr hz, l2inner_projection, hd]
  simp

theorem norm_proj_lowMode {w : TangentialTrace} {δ : ℝ} (hw : ∀ y, ‖w y‖ ≤ δ)
    (r : TorusAngles) (y : Tor3) : ‖projection r .low w y‖ ≤ δ := by
  have : IsProbabilityMeasure (volume : Measure Tor3) := by
    constructor
    simp [volume_pi, Measure.pi_univ]
  let s := projection r .low w
  have hn (x) : ‖s x‖ = ‖s 0‖ := norm_eq_of_parallel (parallel_projection_lowMode r w) x
  suffices h : ‖s 0‖ * ‖s 0‖ ≤ ‖s 0‖ * δ by
    rw [show ‖projection r .low w y‖ = ‖s 0‖ from hn y]
    rcases (norm_nonneg (s 0)).eq_or_lt with hz | hp
    · exact hz ▸ (norm_nonneg _).trans (hw 0)
    exact le_of_mul_le_mul_left h hp
  calc
    ‖s 0‖ * ‖s 0‖ = ∫ x, ⟪s x, s x⟫ := by
      simp only [real_inner_self_eq_norm_mul_norm, hn, integral_const,
        probReal_univ, one_smul]
    _ = ∫ x, ⟪s x, w x⟫ := by
      dsimp only [s]
      rw [← l2inner_projection]
      simp
    _ ≤ ∫ _ : Tor3, ‖s 0‖ * δ := by
      refine integral_mono ?_ (integrable_const _) (fun x => ?_)
      · exact (s.continuous.inner w.continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · exact (real_inner_le_norm _ _).trans
          (mul_le_mul (hn x).le (hw x) (norm_nonneg _) (norm_nonneg _))
    _ = ‖s 0‖ * δ := by simp

end Core

/-!
## Low-mode/hard comparison

Compare two small traces near an axial reference `t`. Use soft/hard splitting
at a *nearby* center `r`. If their hard parts are related by transmission,
the hard quadratic-energy gain dominates the hard cubic change, provided the
soft difference also carries the small (1-h) factor. Thus mere monotonicity
of both energy and cubic on the soft parts suffices to compare total fluxes.

This abstracts both the exterior-test estimate (h=0, second centered
trace 0, `t` varying even through walls) and transmission
(fixed nonresonant reference, h throughout [0,1]).
-/

section Compare

open TangentialTrace Filter Topology

private def mass (u : TangentialTrace) : ℝ := ∫ y, ‖u y‖ ^ 2

private theorem mass_nonneg (u : TangentialTrace) : 0 ≤ mass u :=
  integral_nonneg fun _ => sq_nonneg _

/-- Hypotheses for total flux comparison. Inputs `w w'` are centered
traces, `p n` their respective allowed hard modes. -/
structure Pairing (r t : TorusAngles) (δ h : ℝ) (w w' p n : TangentialTrace) : Prop where
  range : h ∈ Set.Icc 0 1
  norm (y) : ‖w y‖ ≤ δ
  norm' (y) : ‖w' y‖ ≤ δ
  pos : projection t .positive p = p
  neg : projection t .negative n = n
  hard_pos : projection r .low p = 0
  hard_neg : projection r .low n = 0
  split : w = projection r .low w + (p + h • n)
  split' : w' = projection r .low w' + (h • p + n)
  lowMode_energy : energyB t (projection r .low w') (projection r .low w') ≤
      energyB t (projection r .low w) (projection r .low w)
  lowMode_cubic : cubic (projection r .low w' 0) ≤ cubic (projection r .low w 0)
  lowMode_diff : ‖projection r .low w' 0 - projection r .low w 0‖ ≤ 3 * δ * (1 - h)

private theorem cubic_pair {r t : TorusAngles} {δ h : ℝ} {w w' p n : TangentialTrace}
    (hP : Pairing r t δ h w w' p n) :
    (∫ y, cubic (w' y)) - (∫ y, cubic (w y)) ≤
      42 * ‖tri‖ * δ * (1 - h) * (mass p + mass n) := by
  have hs := parallel_projection_lowMode r w
  have hs' := parallel_projection_lowMode r w'
  refine transmission_integral_le tri volume
    (d := ⇑(p + h • n)) (d' := ⇑(h • p + n))
    (projection r .low w).continuous (projection r .low w').continuous p.continuous n.continuous
    hP.range.1 hP.range.2 (by simp) (by simp) ?_ ?_
    (norm_proj_lowMode hP.norm r) (norm_proj_lowMode hP.norm' r) hP.norm hP.norm' ?_ ?_ ?_ ?_
  · intro y; rw [← TangentialTrace.add_apply, ← hP.split]
  · intro y; rw [← TangentialTrace.add_apply, ← hP.split']
  · intro y
    rw [← TangentialTrace.sub_apply, ← map_sub, norm_eq_of_parallel (parallel_projection_lowMode _ _),
      map_sub, TangentialTrace.sub_apply]
    exact hP.lowMode_diff
  · intro y
    rw [← cubic, ← cubic, cubic_eq_of_parallel hs', cubic_eq_of_parallel hs]
    exact hP.lowMode_cubic
  · exact integral_grad_zero hs (by simp [hP.hard_pos, hP.hard_neg])
  · exact integral_grad_zero hs' (by simp [hP.hard_pos, hP.hard_neg])

private theorem energy_pair {r t : TorusAngles} {δ h : ℝ} {w w' p n : TangentialTrace}
    (hP : Pairing r t δ h w w' p n) :
    (1 - h ^ 2) * (energyB t p p - energyB t n n) ≤ energyB t w w - energyB t w' w' := by
  rw [hP.split, hP.split',
    energy_lowMode_split t (r := r) (by simp) (by simp [hP.hard_pos, hP.hard_neg]),
    energy_lowMode_split t (r := r) (d := h • p + n) (by simp) (by simp [hP.hard_pos, hP.hard_neg])]
  simp only [energy_add, energy_smul, energy_add', energy_smul']
  linear_combination hP.lowMode_energy

/-- The local comparison lemma. -/
theorem compare_near (r : TorusAngles) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in 𝓝 r, ∀ h w w' p n,
      Pairing r t δ h w w' p n → total (referenceTrace t + w') ≤ total (referenceTrace t + w) := by
  obtain ⟨a, ha, hp⟩ := energyB_pos_gap r
  obtain ⟨b, hb, hn⟩ := energyB_neg_gap r
  let K := 42 * ‖tri‖
  have hK : 0 ≤ K := by unfold K; positivity
  obtain ⟨δ, hδ, hsmall⟩ : ∃ δ : ℝ, 0 < δ ∧ K * δ ≤ min a b := by
    refine ⟨min a b / (K + 1), by positivity, ?_⟩
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith [lt_min ha hb]
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hp, hn] with t htp htn
  intro h w w' p n hP
  rw [recenter, recenter]
  suffices hgain :
      K * δ * (1 - h) * (mass p + mass n) ≤
        (1 - h ^ 2) * (energyB t p p - energyB t n n) by
    have hc := (cubic_pair hP).trans (hgain.trans (energy_pair hP))
    linear_combination hc
  have hh0 : 0 ≤ 1 - h := sub_nonneg.mpr hP.range.2
  have hh : 1 - h ≤ 1 - h ^ 2 :=
    sub_le_sub_left (by rw [sq]; exact mul_le_of_le_one_right hP.range.1 hP.range.2) _
  rw [mul_comm (K * δ), mul_assoc]
  refine mul_le_mul hh ?_
    (mul_nonneg (mul_nonneg hK hδ.le) (add_nonneg (mass_nonneg p) (mass_nonneg n))) (hh0.trans hh)
  rw [mul_add, sub_eq_add_neg]
  exact add_le_add
    ((mul_le_mul_of_nonneg_right (le_min_iff.mp hsmall).1 (mass_nonneg p)).trans
      (htp p hP.pos hP.hard_pos))
    ((mul_le_mul_of_nonneg_right (le_min_iff.mp hsmall).2 (mass_nonneg n)).trans
      (htn n hP.neg hP.hard_neg))

end Compare

/-!
## Low-mode coordinates for the cubic

Two cases:
* Axial displacement zero: cubic equals the soft spinor cubic.
* No spinor modes, soft data related by transmission: cubics agree exactly.
  This motivates the asymmetric transmission factors h² and h.
-/

section Coord

open TangentialTrace

theorem cubic_of_axial_zero {q : TangentialFiber} (hx : q.connection 0 = 0) :
    cubic q = lowModeCubic (ComplexAdjoint.mk (q.connection 1) (q.connection 2)) q.spinor := by
  rw [lowModeCubic, lowModeTrilinear_apply, ComplexAdjoint.re_mk, ComplexAdjoint.im_mk, Spinor.omega_skew, neg_neg,
    Spinor.omega_def, ← Spinor.real_inner_eq]
  simp [cubic_eq, hx, nonlin_matter, Fin.sum_univ_three, Spinor.cliff_two, Spinor.cliff_three]

section Tr

variable {t : TorusAngles}

theorem cubic_proj_lowMode {u : TangentialTrace} (hx : axialProjection t u = 0) :
    cubic (projection t .low u 0) = lowModeCubic (transverseProjection t u) (spinorProjection t u) := by
  rw [coe_transverseProjection, coe_spinorProjection]
  exact cubic_of_axial_zero (by simp only [← coe_axialProjection, hx]; rfl)

theorem v_proj_lowMode_zero (ht : t.res = ∅) (u : TangentialTrace) :
    (projection t .low u 0).spinor = 0 := by
  rw [← coe_spinorProjection, (LowModes.subsingleton_spinorSpace ht).allEq (spinorProjection t u) 0]
  rfl

end Tr

private def axial (q : TangentialFiber) := TangentialFiber.vec 0 (q.connection 0)

private theorem axial_bounds (q : TangentialFiber) :
    ‖axial q‖ ≤ ‖q‖ ∧ ‖q - axial q‖ ≤ ‖q‖ := by
  have h : ‖q - axial q‖ ^ 2 + ‖axial q‖ ^ 2 = ‖q‖ ^ 2 := by
    rw [norm_sub_sq_real]
    have he : ‖axial q‖ ^ 2 = ⟪q, axial q⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [axial, TangentialFiber.inner_vec_right, TangentialFiber.a_vec, Pi.single_eq_same]
    rw [he]
    ring
  constructor
  · exact le_of_sq_le_sq (by linarith [sq_nonneg ‖q - axial q‖]) (norm_nonneg _)
  · exact le_of_sq_le_sq (by linarith [sq_nonneg ‖axial q‖]) (norm_nonneg _)

private theorem transmission_fiber {q q' : TangentialFiber} {δ h : ℝ}
    (hh : h ∈ Set.Icc 0 1)
    (hx : q.connection 0 = h ^ 2 • q'.connection 0)
    (hy : q'.connection 1 = h • q.connection 1)
    (hz : q'.connection 2 = h • q.connection 2)
    (hv : q.spinor = 0) (hv' : q'.spinor = 0)
    (hq : ‖q‖ ≤ δ) (hq' : ‖q'‖ ≤ δ) :
    cubic q' = cubic q ∧ ‖q' - q‖ ≤ 3 * δ * (1 - h) := by
  constructor
  · rw [cubic_eq, cubic_eq, hv, hv', hx, hy, hz]
    simp only [inner_zero_right, add_zero, map_smul, _root_.smul_apply, real_inner_smul_left,
      real_inner_smul_right]
    ring
  · have he : q' - q = (1 - h ^ 2) • axial q' - (1 - h) • (q - axial q) := by
      refine TangentialFiber.ext ?_ ?_
      · intro i; fin_cases i <;> simp [axial, hx, hy, hz, sub_smul]
      · simp [axial, hv, hv']
    rw [he]
    have h1 : 0 ≤ 1 - h := sub_nonneg.mpr hh.2
    have h2 : 0 ≤ 1 - h ^ 2 := by nlinarith [hh.1, hh.2]
    apply (norm_sub_le ..).trans
    rw [norm_smul, norm_smul, Real.norm_of_nonneg h2, Real.norm_of_nonneg h1]
    calc
      _ ≤ (2 * (1 - h)) * δ + (1 - h) * δ :=
        add_le_add
          (mul_le_mul (by linarith [sq_nonneg (1 - h)]) ((axial_bounds q').1.trans hq')
            (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_left ((axial_bounds q).2.trans hq) h1)
      _ = _ := by ring

/-- Cubic cancellation and a bound on the change in low-mode energy under transmission. -/
theorem transmission_lowMode {t : TorusAngles} (ht : t.res = ∅)
    {u v : TangentialTrace} {δ h : ℝ} (hh : h ∈ Set.Icc 0 1)
    (hx : axialProjection t u = h ^ 2 • axialProjection t v) (hz : transverseProjection t v = h • transverseProjection t u)
    (hu : ‖projection t .low u 0‖ ≤ δ) (hv : ‖projection t .low v 0‖ ≤ δ) :
    cubic (projection t .low v 0) = cubic (projection t .low u 0) ∧
      ‖projection t .low v 0 - projection t .low u 0‖ ≤ 3 * δ * (1 - h) := by
  have hz' : (transverseProjection t v : ComplexAdjoint) = h • (transverseProjection t u : ComplexAdjoint) := by rw [hz]; rfl
  rw [coe_transverseProjection, coe_transverseProjection] at hz'
  refine transmission_fiber hh ?_ ?_ ?_ (v_proj_lowMode_zero ht _) (v_proj_lowMode_zero ht _) hu hv
  · rw [← coe_axialProjection, ← coe_axialProjection, hx]; rfl
  · simpa using congrArg ComplexAdjoint.re hz'
  · simpa using congrArg ComplexAdjoint.im hz'

end Coord

/-!
## Estimates on the total flux

For transmission, the local comparison lemma applies directly. Exterior
comparisons are instead made with the reference trace; here we also need
preservation of the soft cubic sign as modes become soft.
-/

section Total

open TangentialTrace Filter Topology

private theorem split_of_l_zero {t : TorusAngles} {q : TangentialTrace}
    (hl : longitudinalProjection t q = 0) :
    q = projection t .low q + (projection t .positive q + projection t .negative q) := by
  symm
  rw [add_comm]
  have hl' : projection t .longitudinal q = 0 := by rw [← coe_l, hl]; rfl
  simpa only [hl', add_zero] using projection_split t q

theorem total_transmission {t : TorusAngles} (ht : t.res = ∅) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ h ∈ Set.Icc (0 : ℝ) 1, ∀ u v : TangentialTrace,
      Transmission t h u v →
      (∀ y, ‖u y - flatReference t‖ ≤ δ) → (∀ y, ‖v y - flatReference t‖ ≤ δ) → total v ≤ total u := by
  obtain ⟨δ, hδ, hcmp⟩ := compare_near t
  refine ⟨δ, hδ, ?_⟩
  intro h hh u v H hu hv
  let a := u - referenceTrace t
  let b := v - referenceTrace t
  have ha (y) : ‖a y‖ ≤ δ := by simpa [a] using hu y
  have hb (y) : ‖b y‖ ≤ δ := by simpa [b] using hv y
  suffices P : Pairing t t δ h a b (projection t .positive a) (projection t .negative b) by
    simpa [a, b] using hcmp.self_of_nhds _ _ _ _ _ P
  have hs := transmission_lowMode ht hh H.x H.z
    (norm_proj_lowMode ha t 0) (norm_proj_lowMode hb t 0)
  have hp : projection t .positive b = h • projection t .positive a := by
    rw [← coe_p, ← coe_p, H.p]; rfl
  have hn : projection t .negative a = h • projection t .negative b := by
    rw [← coe_n, ← coe_n, H.n]; rfl
  exact {
    range := hh
    norm := ha
    norm' := hb
    pos := by simp
    neg := by simp
    hard_pos := by simp
    hard_neg := by simp
    split := by rw [← hn]; exact split_of_l_zero H.l_zero
    split' := by rw [← hp]; exact split_of_l_zero H.cap_l_zero
    lowMode_energy := by
      rw [energy_of_lowMode t (by simp), energy_of_lowMode t (by simp)]
    lowMode_cubic := hs.1.le
    lowMode_diff := hs.2 }

private theorem energy_front {t : TorusAngles} {q : TangentialTrace}
    (hn : projection t .negative q = 0) (hl : projection t .longitudinal q = 0) : 0 ≤ energyB t q q := by
  have hq := projection_split t q
  rw [hn, hl, add_zero, add_zero, add_comm] at hq
  rw [← hq, energy_lowMode_split t (r := t) (by simp) (by simp),
    energy_of_lowMode t (by simp), zero_add]
  exact energyB_pos_nonneg ..

private theorem pos_hard_of_front {t r : TorusAngles} {q : TangentialTrace}
    (hn : projection t .negative q = 0) (hl : projection t .longitudinal q = 0)
    (hs : projection t .low (projection r .low q) = projection t .low q) :
    projection t .positive (q - projection r .low q) = q - projection r .low q := by
  let d := q - projection r .low q
  have hn' : projection t .negative d = 0 := by
    rw [map_sub, projection_comm_lowMode, hn, map_zero, sub_self]
  have hl' : projection t .longitudinal d = 0 := by
    rw [map_sub, projection_comm_lowMode, hl, map_zero, sub_self]
  have hs' : projection t .low d = 0 := by rw [map_sub, hs, sub_self]
  simpa only [hn', hl', hs', add_zero] using projection_split t d

private theorem total_supported_near (r : TorusAngles) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ t in 𝓝 r, ∀ u : TangentialTrace,
      Supported t u → (∀ y, ‖u y - flatReference t‖ ≤ δ) → 0 ≤ total u := by
  obtain ⟨δ, hδ, hcmp⟩ := compare_near r
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [hcmp, eventually_lowModeCubic r, eventually_projection_lowMode r] with t ht hc hs
  intro u H hu
  let q := u - referenceTrace t
  have hq (y) : ‖q y‖ ≤ δ := by simpa [q] using hu y
  have hn : projection t .negative q = 0 := by rw [← coe_n, H.n_zero]; rfl
  have hl : projection t .longitudinal q = 0 := by rw [← coe_l, H.l_zero]; rfl
  suffices P : Pairing r t δ 0 q 0 (q - projection r .low q) 0 by
    simpa [q] using ht _ _ _ _ _ P
  exact {
    range := ⟨le_rfl, zero_le_one⟩
    norm := hq
    norm' := by simpa using hδ.le
    pos := pos_hard_of_front hn hl (hs q)
    neg := by simp
    hard_pos := by simp
    hard_neg := by simp
    split := by simp
    split' := by simp
    lowMode_energy := by
      rw [map_zero, energy_zero]
      exact energy_front (by rw [projection_comm_lowMode, hn, map_zero])
        (by rw [projection_comm_lowMode, hl, map_zero])
    lowMode_cubic := by
      obtain ⟨hx, hmove⟩ := hc q H.n_zero H.l_zero H.x_zero
      rw [map_zero, TangentialTrace.zero_apply, cubic_zero, cubic_proj_lowMode hx, hmove]
      exact H.cubic
    lowMode_diff := by
      rw [map_zero, TangentialTrace.zero_apply, zero_sub, norm_neg, sub_zero, mul_one]
      exact (norm_proj_lowMode hq _ _).trans (by linarith) }

theorem total_supported {K : Set TorusAngles} (hK : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ K, ∀ u : TangentialTrace,
      Supported t u → (∀ y, ‖u y - flatReference t‖ ≤ δ) → 0 ≤ total u := by
  let P (δ : ℝ) (t : TorusAngles) : Prop := ∀ u : TangentialTrace,
    Supported t u → (∀ y, ‖u y - flatReference t‖ ≤ δ) → 0 ≤ total u
  have he : ∀ᶠ δ in 𝓝 (0 : ℝ), ∀ t ∈ K, P δ t := by
    refine hK.eventually_forall_of_forall_eventually (fun r _ => ?_)
    obtain ⟨d, hd, h⟩ := total_supported_near r
    filter_upwards [continuousAt_fst.eventually (eventually_le_nhds hd),
      continuousAt_snd.eventually h] with z hz hs
    exact fun u H hu => hs u H (fun y => (hu y).trans hz)
  have hp : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  exact (hp.and (he.filter_mono nhdsWithin_le_nhds)).exists

end Total

end Yamabe.TorusCap.Flux.SpectralBounds

end

end

end OAI
