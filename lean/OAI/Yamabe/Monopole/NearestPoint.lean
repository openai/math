module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.MetricSpace.Thickening

namespace OAI

/-!
Smooth nearest-point projections near compact group orbits.
-/

@[expose] public section

noncomputable section

open Set Function Metric

namespace Yamabe.Monopole.NormalTube

variable {E : Type*} [MetricSpace E] {S : Set E} {x y p q : E}

/-- `p` is a nearest point in `S` to `y`. -/
def IsNearestPoint (S : Set E) (y p : E) : Prop := p ∈ S ∧ ∀ z ∈ S, dist y p ≤ dist y z

/-- Existence and uniqueness of nearest point. -/
def HasUniqueNearestPoint (S : Set E) (y : E) : Prop := ∃! p : E, IsNearestPoint S y p

open Classical in
/-- A nearest point, when available (otherwise returns `y`). -/
def nearestPoint (S : Set E) (y : E) : E :=
  if h : ∃ p : E, IsNearestPoint S y p then h.choose else y

theorem near_self (hx : x ∈ S) : IsNearestPoint S x x :=
  ⟨hx, fun _ _ => by rw [dist_self]; exact dist_nonneg⟩

theorem IsNearestPoint.dist_eq (h : IsNearestPoint S y p) : dist y p = infDist y S :=
  le_antisymm ((le_infDist (show S.Nonempty from ⟨p, h.1⟩)).mpr h.2)
    (infDist_le_dist_of_mem h.1)

theorem IsNearestPoint.dist_base_le (h : IsNearestPoint S y p) (hx : x ∈ S) :
    dist p x ≤ 2 * dist y x := by
  rw [two_mul]
  exact (dist_triangle p y x).trans (by rw [dist_comm p y]; gcongr; exact h.2 x hx)

theorem exists_near (hc : IsCompact S) (hne : S.Nonempty) (y : E) : ∃ p :
    E, IsNearestPoint S y p := by
  obtain ⟨p, hp, hd⟩ := hc.exists_infDist_eq_dist hne y
  exact ⟨p, hp, fun _ hz => hd ▸ infDist_le_dist_of_mem hz⟩

theorem nearestPoint_spec (h : ∃ p : E, IsNearestPoint S y p) : IsNearestPoint S y
    (nearestPoint S y) := by
  rw [nearestPoint, dite_eq_left h]
  exact h.choose_spec

theorem HasUniqueNearestPoint.near (h : HasUniqueNearestPoint S y) : IsNearestPoint S y
    (nearestPoint S y) :=
  nearestPoint_spec (ExistsUnique.exists h)

theorem HasUniqueNearestPoint.nearestPoint_eq (h : HasUniqueNearestPoint S y)
    (hp : IsNearestPoint S y p) : nearestPoint S y = p :=
  ExistsUnique.unique h h.near hp

theorem HasUniqueNearestPoint.mem (h : HasUniqueNearestPoint S y) : nearestPoint S y ∈ S := h.near.1

theorem HasUniqueNearestPoint.dist_eq (h : HasUniqueNearestPoint S y) : dist y
    (nearestPoint S y) = infDist y S := h.near.dist_eq

theorem hasUniqueNearestPoint_of_mem (hx : x ∈ S) : HasUniqueNearestPoint S x :=
  ⟨x, near_self hx, fun p hp => by
    exact dist_eq_zero.mp (le_antisymm (by simpa using IsNearestPoint.dist_base_le hp hx) dist_nonneg)⟩

theorem nearestPoint_eq_self (hx : x ∈ S) : nearestPoint S x = x :=
  (hasUniqueNearestPoint_of_mem hx).nearestPoint_eq (near_self hx)

variable {F : Type*} [MetricSpace F] {T : Set F} {f : E → F}

private theorem near_iff_map (hf : Isometry f) (hs : f '' S = T) :
    IsNearestPoint T (f y) (f p) ↔ IsNearestPoint S y p := by
  subst T
  simp only [IsNearestPoint, hf.dist_eq, forall_mem_image, hf.injective.mem_set_image]

theorem IsNearestPoint.map (h : IsNearestPoint S y p) (hf : Isometry f) (hs : f '' S = T) :
    IsNearestPoint T (f y) (f p) := (near_iff_map hf hs).mpr h

theorem HasUniqueNearestPoint.map (h : HasUniqueNearestPoint S y) (hf : Isometry f)
    (hs : f '' S = T) :
    HasUniqueNearestPoint T (f y) := by
  refine ⟨_, h.near.map hf hs, ?_⟩
  intro q hq
  obtain ⟨p, -, rfl⟩ := hs ▸ hq.1
  exact congrArg f (h.nearestPoint_eq ((near_iff_map hf hs).mp hq)).symm

theorem HasUniqueNearestPoint.map_nearestPoint (h : HasUniqueNearestPoint S y) (hf : Isometry f)
    (hs : f '' S = T) :
    nearestPoint T (f y) = f (nearestPoint S y) :=
  (h.map hf hs).nearestPoint_eq (h.near.map hf hs)

end Yamabe.Monopole.NormalTube

end

end

/-!
# Compact isometric orbits: assumptions for the nearest-point tube theorem

To minimize dependencies we assume an exponential map open at zero,
instead of importing specific Lie group foundations.
-/

@[expose] public section

noncomputable section

open Set Function Filter Metric
open scoped Topology ContDiff RealInnerProductSpace

namespace Yamabe.Monopole.NormalTube

/-- Isometric action linear in the second variable, with Smoothness tested
in exponential coordinates on the group. -/
structure Representation (G L E : Type*) [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  act : G →* E →L[ℝ] E
  exp : L → G
  isometry (g : G) : Isometry (act g)
  continuous : Continuous (act : G → E →L[ℝ] E)
  smooth : ContDiff ℝ ∞ (fun v : L => act (exp v))
  exp_add_smul (s t : ℝ) (v : L) :
    exp ((s + t) • v) = exp (s • v) * exp (t • v)
  exp_open : 𝓝 (1 : G) ≤ map exp (𝓝 (0 : L))

namespace Representation

variable {G L E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : Representation G L E)

/-- Orbit through `x`. -/
def orbit (x : E) : Set E := range fun g => R.act g x

/-- Orbit differential at the identity. -/
def differential (x : E) : L →L[ℝ] E :=
  fderiv ℝ (fun v => R.act (R.exp v) x) 0

/-- Tangent subspace at `x` to its orbit. -/
def tangent (x : E) : Submodule ℝ E := (R.differential x).range

variable {x y z : E} {g : G}

theorem act_one (x : E) : R.act 1 x = x := by rw [map_one]; rfl

theorem act_mul (g h : G) (x : E) : R.act (g * h) x = R.act g (R.act h x) := by
  rw [map_mul]; rfl

theorem act_inv_act (g : G) (x : E) : R.act (g⁻¹) (R.act g x) = x := by
  rw [← R.act_mul, inv_mul_cancel, R.act_one]

theorem act_act_inv (g : G) (x : E) : R.act g (R.act (g⁻¹) x) = x := by
  rw [← R.act_mul, mul_inv_cancel, R.act_one]

theorem mem_orbit_self (x : E) : x ∈ R.orbit x := ⟨1, R.act_one x⟩

theorem act_mem_orbit (g : G) (x : E) : R.act g x ∈ R.orbit x := ⟨g, rfl⟩

theorem act_mem (g : G) (hy : y ∈ R.orbit x) : R.act g y ∈ R.orbit x := by
  obtain ⟨h, rfl⟩ := hy
  exact ⟨g * h, R.act_mul ..⟩

theorem orbit_eq (hy : y ∈ R.orbit x) : R.orbit y = R.orbit x := by
  ext z
  constructor
  · rintro ⟨g, rfl⟩
    exact R.act_mem g hy
  · rintro ⟨g, rfl⟩
    apply R.act_mem
    obtain ⟨h, rfl⟩ := hy
    exact ⟨h⁻¹, R.act_inv_act h _⟩

theorem image_orbit (g : G) (x : E) : R.act g '' R.orbit x = R.orbit x := by
  ext z
  constructor
  · rintro ⟨_, hy, rfl⟩
    exact R.act_mem _ hy
  · intro hz
    exact ⟨_, R.act_mem g⁻¹ hz, R.act_act_inv ..⟩

theorem isCompact_orbit [CompactSpace G] (x : E) : IsCompact (R.orbit x) :=
  isCompact_range (R.continuous.clm_apply continuous_const)

theorem exp_zero : R.exp 0 = 1 := by
  have h := R.exp_add_smul 0 0 0
  simp only [smul_zero] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

theorem exp_neg (v : L) : R.exp (-v) = (R.exp v)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  simpa [R.exp_zero] using (R.exp_add_smul (-1) 1 v).symm

theorem hasFDerivAt_act (x : E) :
    HasFDerivAt (fun v => R.act (R.exp v) x) (R.differential x) 0 :=
  ((R.smooth.clm_apply contDiff_const).differentiable (by simp) _).hasFDerivAt

theorem differential_mem (x : E) (v : L) :
    R.differential x v ∈ R.tangent x := ⟨v, rfl⟩

end Representation
end Yamabe.Monopole.NormalTube

end

end

/-!
# Two orthogonality lemmas

The normal plane at a point has no other nearby orbit points. This lets
us build a tube without quotient group charts. For displacements by small
exponentials, it follows from mean value along one-parameter subgroups.
Compactness and openness at zero suffice to exhaust a neighborhood.
-/

public section

noncomputable section

open Set Function Filter Metric
open scoped Topology ContDiff RealInnerProductSpace

namespace Yamabe.Monopole.NormalTube.Representation

variable {G L E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : Representation G L E)

theorem hasDerivAt_flow (x : E) (v : L) (t : ℝ) :
    HasDerivAt (fun s : ℝ => R.act (R.exp (s • v)) x)
      (R.act (R.exp (t • v)) (R.differential x v)) t := by
  have ha : HasDerivAt (fun s => (s-t) • v) v t := by
    simpa using ((hasDerivAt_id' t).sub_const t).smul_const v
  have hb : HasDerivAt (fun s => R.act (R.exp ((s-t) • v)) x) (R.differential x v) t :=
    HasFDerivAt.comp_hasDerivAt (l := fun v => R.act (R.exp v) x) (l' := R.differential x)
      t (by simpa using R.hasFDerivAt_act x) ha
  have hc := (R.act (R.exp (t • v))).hasFDerivAt.comp_hasDerivAt t hb
  simpa only [comp_def, ← R.act_mul, ← R.exp_add_smul, add_sub_cancel] using hc

/-- Minimizing displacements are normal. -/
theorem normal {x y : E} (h : IsNearestPoint (R.orbit x) y x) :
    y - x ∈ (R.tangent x)ᗮ := by
  rw [Submodule.mem_orthogonal]
  rintro _ ⟨v, rfl⟩
  have hm : IsLocalMin (fun t : ℝ => ‖y - R.act (R.exp (t • v)) x‖ ^ 2) 0 := by
    refine Eventually.of_forall fun t => ?_
    dsimp only
    rw [zero_smul, R.exp_zero, R.act_one, ← dist_eq_norm, ← dist_eq_norm]
    exact sq_le_sq₀ dist_nonneg dist_nonneg |>.mpr (h.2 _ (R.act_mem_orbit _ _))
  rw [real_inner_comm]
  simpa [R.exp_zero, R.act_one] using
    hm.hasDerivAt_eq_zero ((R.hasDerivAt_flow x v 0).const_sub y).norm_sq

private theorem exp_error (x : E) :
    ∀ᶠ v in 𝓝 (0 : L), ‖R.act (R.exp v) x - x - R.differential x v‖ ≤
      (1 / 2 : ℝ) * ‖R.differential x v‖ := by
  obtain ⟨δ, hd, hd'⟩ := continuousAt_iff.mp (R.smooth.continuous.continuousAt (x := 0))
    (1 / 2) (by norm_num)
  filter_upwards [ball_mem_nhds (0 : L) hd] with v hv
  let w := R.differential x v
  have ha (t : ℝ) : HasDerivAt (fun s : ℝ => R.act (R.exp (s • v)) x - s • w)
      (R.act (R.exp (t • v)) w - w) t :=
    (R.hasDerivAt_flow x v t).sub (by simpa using (hasDerivAt_id' t).smul_const w)
  have hb (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖R.act (R.exp (t • v)) w - w‖ ≤ (1 / 2) * ‖w‖ := by
    have htv : dist (t • v) 0 < δ := by
      rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v) ht.2) (by simpa using hv)
    have hdv := (hd' htv).le
    rw [dist_eq_norm, R.exp_zero, map_one] at hdv
    exact (R.act (R.exp (t • v)) - 1).le_of_opNorm_le hdv w
  rw [sub_right_comm]
  simpa [R.exp_zero, R.act_one] using
    (convex_Icc 0 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (ha t).hasDerivWithinAt) hb (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one)

private theorem eq_if_normal {a w : E}
    (hb : ‖a - w‖ ≤ (1 / 2 : ℝ) * ‖w‖) (hn : ⟪w, a⟫ = 0) :
    a = 0 := by
  have hb' := sq_le_sq₀ (norm_nonneg (a - w))
    (show 0 ≤ (1 / 2 : ℝ) * ‖w‖ from by positivity) |>.mpr hb
  rw [norm_sub_sq_real, real_inner_comm, hn, mul_pow] at hb'
  apply norm_eq_zero.mp
  nlinarith only [hb']

variable [IsTopologicalGroup G] [CompactSpace G]

/-- For any condition on orbit points invariant under equality of the
orbit point, it suffices to test near zero in exponential coordinates to
deduce the condition on all nearby points of the orbit. -/
theorem eventually_orbit {x : E} {P : E → Prop}
    (h : ∀ᶠ v in 𝓝 (0 : L), P (R.act (R.exp v) x)) :
    ∀ᶠ y in 𝓝 x, y ∈ R.orbit x → P y := by
  have h1 : ∀ᶠ g in 𝓝 (1 : G), P (R.act g x) :=
    R.exp_open (eventually_map.mpr h)
  have hall (g : G) (hg : R.act g x = x) :
      ∀ᶠ g' in 𝓝 g, P (R.act g' x) := by
    have hgi : R.act (g⁻¹) x = x :=
      (congrArg (R.act g⁻¹) hg.symm).trans (R.act_inv_act g x)
    have ht : Tendsto (· * g⁻¹) (𝓝 g) (𝓝 (1 : G)) := by
      simpa using (show Tendsto id (𝓝 g) (𝓝 g) from tendsto_id) |>.mul_const g⁻¹
    simpa only [R.act_mul, hgi] using ht.eventually h1
  let U := interior {g : G | P (R.act g x)}
  have hc : IsClosed ((fun g => R.act g x) '' Uᶜ) :=
    (R.continuous.clm_apply continuous_const).isClosedMap _ isOpen_interior.isClosed_compl
  have hx : x ∉ (fun g => R.act g x) '' Uᶜ := by
    rintro ⟨g, hgu, hg⟩
    exact hgu (mem_interior_iff_mem_nhds.mpr (hall g hg))
  filter_upwards [hc.isOpen_compl.mem_nhds hx] with y hy
  rintro ⟨g, rfl⟩
  have hg : g ∈ U := by
    by_contra hn
    exact hy ⟨g, hn, rfl⟩
  exact (interior_subset : U ⊆ _) hg

/-- The normal plane at `x` has no other nearby orbit points. -/
theorem eventually_normal_rigid (x : E) :
    ∀ᶠ y in 𝓝 x, y ∈ R.orbit x → y - x ∈ (R.tangent x)ᗮ → y = x := by
  apply R.eventually_orbit
  filter_upwards [R.exp_error x] with v hv hn
  exact sub_eq_zero.mp (eq_if_normal hv (hn _ (R.differential_mem _ _)))

end Yamabe.Monopole.NormalTube.Representation

end

end

/-!
# NormalTube theorem for compact isometric orbits

At each orbit point `x`, split `E` as tangent plus normal. The map
`F(t+n) = exp(h(t)) (x+n)`, for any right inverse `h` of the orbit
differential onto its range, is a local diffeomorphism by IFT. Every
nearby orbit point has inverse coordinates `t+0` (normal rigidity
lemma). A nearest point must be `exp(h(t)) x`, by the elementary
orthogonality property. Consequences:

* unique nearest points in a tube, smoothly varying
* smooth local transport
* points on short normal rays at `x` have nearest point `x` itself.
-/

public section

noncomputable section

open Set Function Filter Metric
open scoped Topology ContDiff RealInnerProductSpace

namespace Yamabe.Monopole.NormalTube.Representation

private theorem localInverse {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (F : E → E) (x : E)
    (h0 : F 0 = x) (h : ContDiff ℝ ∞ F)
    (hd : HasFDerivAt F (ContinuousLinearMap.id ℝ E) 0) :
    ∃ f : E → E, (∀ᶠ z in 𝓝 0, f (F z) = z) ∧
      ∀ᶠ y in 𝓝 x, F (f y) = y ∧ ContDiffAt ℝ ∞ f y := by
  subst x
  let I := ContinuousLinearEquiv.refl ℝ E
  change HasFDerivAt F (I : E →L[ℝ] E) 0 at hd
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp

  let e := h.contDiffAt.toOpenPartialHomeomorph F hd hn
  have hs : 0 ∈ e.source := h.contDiffAt.mem_toOpenPartialHomeomorph_source hd hn
  have ht : F 0 ∈ e.target := e.map_source hs
  have hl : e.symm (F 0) = 0 := e.left_inv hs
  have hv : ∀ᶠ y in 𝓝 (F 0), ∃ L : E ≃L[ℝ] E,
      (L : E →L[ℝ] E) = fderiv ℝ F (e.symm y) := by
    have hc : ContinuousAt (fun y => fderiv ℝ F (e.symm y)) (F 0) :=
      ((h.continuous_fderiv (by simp)).continuousAt.comp (e.symm.continuousAt ht))
    exact hc (ContinuousLinearEquiv.isOpen.mem_nhds (show fderiv ℝ F (e.symm (F 0)) ∈ _
      from ⟨I, by rw [hl, hd.fderiv]⟩))
  refine ⟨e.symm, ?_, ?_⟩
  · filter_upwards [e.open_source.mem_nhds hs] with z hz using e.left_inv hz
  · filter_upwards [e.open_target.mem_nhds ht, hv] with y hy hv'
    obtain ⟨L, hL⟩ := hv'
    have hd' : HasFDerivAt F (L : E →L[ℝ] E) (e.symm y) := by
      rw [hL]
      exact (h.differentiable (by simp) _).hasFDerivAt
    exact ⟨e.right_inv hy, e.contDiffAt_symm hy hd' h.contDiffAt⟩

variable {G L E : Type*} [Group G] [TopologicalSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : Representation G L E)
variable [FiniteDimensional ℝ E]

private theorem exists_splitting (x : E) :
    ∃ H : E →L[ℝ] L,
      (∀ z, R.differential x (H z) = (R.tangent x).starProjection z) ∧
      (∀ z ∈ (R.tangent x)ᗮ, H z = 0) := by
  let D := (R.differential x).toLinearMap
  obtain ⟨h, hh⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  change (R.tangent x) →ₗ[ℝ] L at h
  refine ⟨h.toContinuousLinearMap.comp (R.tangent x).orthogonalProjectionOnto,
    fun z => ?_, fun z hz => ?_⟩
  · exact congrArg Subtype.val (LinearMap.congr_fun hh
      ((R.tangent x).orthogonalProjectionOnto z))
  · have hz' : (R.tangent x).orthogonalProjectionOnto z = 0 :=
      Subtype.ext ((R.tangent x).starProjection_apply_eq_zero_iff.mpr hz)
    rw [ContinuousLinearMap.comp_apply, hz', map_zero]

private def shoot (x : E) (H : E →L[ℝ] L) (z : E) : E :=
  R.act (R.exp (H z)) (x + (z - (R.tangent x).starProjection z))

private theorem shoot_zero (x : E) (H : E →L[ℝ] L) : R.shoot x H 0 = x := by
  simp only [shoot, map_zero, R.exp_zero, sub_zero, add_zero, R.act_one]

private theorem shoot_smooth (x : E) (H : E →L[ℝ] L) :
    ContDiff ℝ ∞ (R.shoot x H) :=
  (R.smooth.comp H.contDiff).clm_apply (contDiff_const.add
    (contDiff_id.sub (R.tangent x).starProjection.contDiff))

private theorem shoot_deriv (x : E) (H : E →L[ℝ] L)
    (hH : ∀ z, R.differential x (H z) = (R.tangent x).starProjection z) :
    HasFDerivAt (R.shoot x H) (ContinuousLinearMap.id ℝ E) 0 := by
  let A : E → E →L[ℝ] E := fun z => R.act (R.exp (H z))
  let P := (R.tangent x).starProjection
  let Q := ContinuousLinearMap.id ℝ E - P
  have ha : HasFDerivAt (fun z => A z x) P 0 := by
    have hd : HasFDerivAt (fun v => R.act (R.exp v) x) (R.differential x) (H 0) := by
      rw [map_zero]
      exact R.hasFDerivAt_act _
    rw [show P = (R.differential x).comp H from
      (ContinuousLinearMap.ext hH).symm]
    exact hd.comp 0 H.hasFDerivAt
  have hb : HasFDerivAt (fun z => A z (Q z)) Q 0 := by
    have ha' : HasFDerivAt A (fderiv ℝ A 0) 0 :=
      ((R.smooth.comp H.contDiff).differentiable (by simp) _).hasFDerivAt
    have ha0 : A 0 = ContinuousLinearMap.id ℝ E := by
      change R.act (R.exp (H 0)) = _
      rw [map_zero, R.exp_zero, map_one]; rfl
    simpa only [ha0, map_zero, add_zero, ContinuousLinearMap.id_comp] using
      ha'.clm_apply Q.hasFDerivAt
  change HasFDerivAt (fun z => A z (x + Q z)) _ _
  rw [show ContinuousLinearMap.id ℝ E = P + Q from (add_sub_cancel ..).symm]
  simp only [map_add]
  exact ha.add hb

variable [IsTopologicalGroup G] [CompactSpace G]

private theorem shoot_reduced (x : E) (H : E →L[ℝ] L) :
    ∀ᶠ z in 𝓝 0, R.shoot x H z ∈ R.orbit x →
      R.shoot x H z = R.act (R.exp (H z)) x := by
  let Q := ContinuousLinearMap.id ℝ E - (R.tangent x).starProjection
  have ht : Tendsto (fun z => x + Q z) (𝓝 0) (𝓝 x) := by
    simpa using (Q.continuous.tendsto 0).const_add x
  filter_upwards [ht.eventually (R.eventually_normal_rigid x)] with z hz hz'
  have hmem : x + Q z ∈ R.orbit x := by
    change R.act (R.exp (H z)) (x + Q z) ∈ _ at hz'
    simpa only [R.act_inv_act] using R.act_mem (R.exp (H z))⁻¹ hz'
  have heq : x + Q z = x := by
    apply hz hmem
    rw [add_sub_cancel_left]
    exact Submodule.sub_starProjection_mem_orthogonal _
  exact congrArg (R.act (R.exp (H z))) heq

private theorem nearest_local (x : E) (H : E →L[ℝ] L)
    (hH : ∀ z ∈ (R.tangent x)ᗮ, H z = 0)
    (f : E → E) (ht : Tendsto f (𝓝 x) (𝓝 0))
    (hl : ∀ᶠ z in 𝓝 0, f (R.shoot x H z) = z)
    (hr : ∀ᶠ p in 𝓝 x, R.shoot x H (f p) = p) :
    ∀ᶠ y in 𝓝 x, ∀ p, IsNearestPoint (R.orbit x) y p →
      p = R.act (R.exp (H (f y))) x := by
  obtain ⟨r, hrp, hrs⟩ := Metric.eventually_nhds_iff.mp hl
  have hp : ∀ᶠ p in 𝓝 x, R.shoot x H (f p) = p ∧
      (p ∈ R.orbit x → p = R.act (R.exp (H (f p))) x) ∧ ‖f p‖ < r / 2 := by
    filter_upwards [hr, ht.eventually (R.shoot_reduced x H),
      ht.eventually (ball_mem_nhds 0 (half_pos hrp))] with p he hp hr'
    rw [he] at hp
    exact ⟨he, hp, by simpa using hr'⟩
  obtain ⟨s, hsp, hps⟩ := Metric.eventually_nhds_iff.mp hp
  filter_upwards [ball_mem_nhds x (half_pos hrp), ball_mem_nhds x (half_pos hsp)]
    with y hyr hys p hp
  have hpx : dist p x < s :=
    calc dist p x ≤ 2 * dist y x := hp.dist_base_le (R.mem_orbit_self x)
         _ < s := by rw [mul_comm]; exact (lt_div_iff₀ (by norm_num)).mp hys
  obtain ⟨hs, hp', hfp⟩ := hps hpx
  let g := R.exp (H (f p))
  have he : p = R.act g x := hp' hp.1
  let n := R.act (g⁻¹) y - x
  have he' : R.act g n = y - p := by
    dsimp only [n]
    rw [map_sub, R.act_act_inv, ← he]
  have hei : R.act g⁻¹ p = x := by rw [he, R.act_inv_act]
  have hn : n ∈ (R.tangent x)ᗮ := by
    have h := hp.map (R.isometry g⁻¹) (R.image_orbit _ x)
    rw [hei] at h
    exact R.normal h
  have hnorm : ‖n‖ < r / 2 :=
    calc ‖n‖ = dist y p := by
            rw [← (R.isometry g⁻¹).dist_eq y p, hei, dist_eq_norm]
         _ ≤ dist y x := hp.2 x (R.mem_orbit_self x)
         _ < _ := hyr
  have hs' : R.shoot x H (f p + n) = y := by
    unfold shoot at hs ⊢
    rw [map_add H, hH n hn, add_zero, map_add (R.tangent x).starProjection,
        (R.tangent x).starProjection_apply_eq_zero_iff.mpr hn, add_zero,
        add_sub_right_comm, ← add_assoc, map_add, hs, he', add_sub_cancel]
  have hy : f y = f p + n := by
    conv_lhs => rw [← hs']
    apply hrs
    rw [dist_zero_right]
    exact (norm_add_le _ _).trans_lt ((add_lt_add hfp hnorm).trans_eq (add_halves _))
  rw [hy, map_add, hH n hn, add_zero]
  exact he

/-- Local smooth tube theorem. In particular, a short normal ray has
foot the starting point. -/
theorem tube (x : E) :
    ∃ a : E → L, a x = 0 ∧
      ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ a y ∧
        HasUniqueNearestPoint (R.orbit x) y ∧ nearestPoint (R.orbit x) y = R.act (R.exp (a y)) x ∧
        (y - x ∈ (R.tangent x)ᗮ → a y = 0) := by
  obtain ⟨H, hH, hH'⟩ := R.exists_splitting x
  obtain ⟨f, hl, hr⟩ := localInverse _ x (R.shoot_zero x H)
    (R.shoot_smooth x H) (R.shoot_deriv x H hH)
  have hf : f x = 0 := by
    have he := hl.self_of_nhds
    rwa [shoot_zero] at he
  have ht : Tendsto f (𝓝 x) (𝓝 0) := by
    rw [← hf]
    exact hr.self_of_nhds.2.continuousAt
  refine ⟨H ∘ f, by rw [comp_apply, hf, map_zero], ?_⟩
  have hl' : ∀ᶠ y in 𝓝 x, f (R.shoot x H (y - x)) = y - x :=
    (show Tendsto (fun y => y - x) (𝓝 x) (𝓝 0) from by
      simpa using (tendsto_id : Tendsto id (𝓝 x) (𝓝 x)).sub_const x).eventually hl
  filter_upwards [hr, hl', R.nearest_local x H hH' f ht hl (hr.mono (fun _ h => h.1))]
    with y hr' hl' hp
  obtain ⟨p, hn⟩ := exists_near (R.isCompact_orbit x) ⟨x, R.mem_orbit_self x⟩ y
  have hg : HasUniqueNearestPoint (R.orbit x) y :=
    ⟨p, hn, fun q hq => (hp q hq).trans (hp p hn).symm⟩
  refine ⟨H.contDiff.contDiffAt.comp y hr'.2, hg, hp _ hg.near, ?_⟩
  intro h
  rw [shoot, hH' _ h, R.exp_zero, R.act_one,
      (R.tangent x).starProjection_apply_eq_zero_iff.mpr h, sub_zero, add_sub_cancel] at hl'
  rw [comp_apply, hl', hH' _ h]

theorem eventually_nearestPoint_normal (x : E) :
    ∀ᶠ y in 𝓝 x, y - x ∈ (R.tangent x)ᗮ → nearestPoint (R.orbit x) y = x := by
  obtain ⟨a, -, h⟩ := R.tube x
  filter_upwards [h] with y hy hn
  rw [hy.2.2.1, hy.2.2.2 hn, R.exp_zero, R.act_one]

theorem eventually_contDiffAt_nearestPoint (x : E) :
    ∀ᶠ y in 𝓝 x, HasUniqueNearestPoint (R.orbit x) y ∧ ContDiffAt ℝ ∞ (nearestPoint (R.orbit x)) y := by
  obtain ⟨a, -, h⟩ := R.tube x
  filter_upwards [h.eventually_nhds] with y hy
  refine ⟨hy.self_of_nhds.2.1, ?_⟩
  exact ((R.smooth.clm_apply (contDiff_const (c := x))).contDiffAt.comp y
      hy.self_of_nhds.1).congr_of_eventuallyEq (hy.mono fun _ h => h.2.2.1)

theorem exists_tube (x : E) :
    ∃ r > 0, ∀ y : E, infDist y (R.orbit x) < r →
      HasUniqueNearestPoint (R.orbit x) y ∧ ContDiffAt ℝ ∞ (nearestPoint (R.orbit x)) y := by
  have hs : R.orbit x ⊆ interior {y | HasUniqueNearestPoint (R.orbit x) y ∧ ContDiffAt ℝ ∞
      (nearestPoint (R.orbit x)) y} := by
    intro y hy
    rw [← R.orbit_eq hy, mem_interior_iff_mem_nhds]
    exact R.eventually_contDiffAt_nearestPoint y
  obtain ⟨r, hr, ht⟩ := (R.isCompact_orbit x).exists_thickening_subset_open isOpen_interior hs
  refine ⟨r, hr, fun y hy => (ht.trans interior_subset) ?_⟩
  exact (mem_thickening_iff_infDist_lt ⟨x, R.mem_orbit_self x⟩).mpr hy

/-- Plot lifting through the orbit map. -/
theorem exists_lift {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → E} {u : V} {n : WithTop ℕ∞}
    (hn : n ≤ ∞) (hf : ContDiffAt ℝ n f u)
    (ho : ∀ᶠ v in 𝓝 u, f v ∈ R.orbit (f u)) :
    ∃ a : V → L, ContDiffAt ℝ n a u ∧ a u = 0 ∧
      ∀ᶠ v in 𝓝 u, f v = R.act (R.exp (a v)) (f u) := by
  obtain ⟨a, ha, h⟩ := R.tube (f u)
  refine ⟨a ∘ f, (h.self_of_nhds.1.of_le hn).comp u hf, ha, ?_⟩
  filter_upwards [ho, hf.continuousAt.eventually h] with v hv hv'
  exact (nearestPoint_eq_self hv).symm.trans hv'.2.2.1

end Yamabe.Monopole.NormalTube.Representation

end

end

end OAI
