module

public import OAI.Yamabe.Monopole.OrbitDistancesDef
public import OAI.Yamabe.Monopole.AlmostKahlerCombined
import OAI.Yamabe.Monopole.AlmostKahlerFrameBasic
import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Monopole.OrbitMetric

namespace OAI

/-! Distances to calibrated orbits. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

public section
namespace Yamabe.Monopole.TwistedAlmostKahler
open Manifolds
open Filter Topology
open scoped Yamabe.NormedInstances

section Point
variable {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {a : TwistedAlmostKahler E} {θ : E →L[ℝ] E4}

private structure InvariantScalar (d : Spinor → ℝ) : Prop where
  lip : LipschitzWith 1 d
  gauge (k : CoveringGaugeGroup) (v) : d (Spinor.gaugeLift k v) = d v
  phase (z : Circle) (v) : d ((z : ℂ) • v) = d v
  j (v) : d (Spinor.j v) = d v

variable {d : Spinor → ℝ}

private theorem inv_reg : InvariantScalar Spinor.distRegularOrbit :=
  ⟨Spinor.lipschitz_distRegularOrbit, (by intro k v; rw [Spinor.gaugeLift_eq, Spinor.distRegularOrbit_gaugeLift0]), Spinor.distRegularOrbit_phase, Spinor.distRegularOrbit_j⟩

private theorem inv_all : InvariantScalar Spinor.distCalibratedOrbits :=
  ⟨Spinor.lipschitz_distCalibratedOrbits, (by intro k v; rw [Spinor.gaugeLift_eq, Spinor.distCalibratedOrbits_gaugeLift0]), Spinor.distCalibratedOrbits_phase, Spinor.distCalibratedOrbits_j⟩

private theorem adapted_lift (h : Regular a θ) : Adapted a θ (SpinGaugeGroup.rot (lift a θ)) := by
  simpa only [lift, SpinGaugeGroup.rot_split] using h.adapted

private theorem cross (p q : SpinGaugeGroup) (v : Spinor) :
    SpinGaugeGroup.pos p v = SpinGaugeGroup.pos (p * q) (SpinGaugeGroup.pos q⁻¹ v) := by
  rw [← cle_mul_apply, ← map_mul, mul_inv_cancel_right]

private theorem InvariantScalar.lipschitz (hd : InvariantScalar d) (p : SpinGaugeGroup) :
    LipschitzWith 1 (fun v => d (SpinGaugeGroup.pos p v)) := by
  have h : Isometry (SpinGaugeGroup.pos p) := isometry_iff_dist_eq.mpr fun x y => by
    rw [dist_eq_norm, ← map_sub, SpinGaugeGroup.norm_pos, ← dist_eq_norm]
  simpa only [one_mul] using! hd.lip.comp h.lipschitzWith

private theorem InvariantScalar.vertical (hd : InvariantScalar d)
    (p : SpinGaugeGroup) {k : SpinGaugeGroup} (hk : SpinGaugeGroup.rot k = 1) (v : Spinor) :
    d (SpinGaugeGroup.pos p⁻¹ (SpinGaugeGroup.pos k v)) = d (SpinGaugeGroup.pos p⁻¹ v) := by
  have hr : SpinGaugeGroup.rot (p⁻¹ * k * p) = 1 := by simp [hk]
  obtain ⟨g,hg⟩ := GaugeGroup.proj_surjective (SpinGaugeGroup.vert (p⁻¹ * k * p))
  rw [← cle_mul_apply, ← map_mul, cross _ p, SpinGaugeGroup.pos_of_rot_eq_one hr,
    ← hg, Spinor.gauge_proj, hd.gauge]

private theorem InvariantScalar.eq (hd : InvariantScalar d) (h : Regular a θ)
    {r : SpinGaugeGroup} (hr : Adapted a θ (SpinGaugeGroup.rot r)) (v : Spinor) :
    d (SpinGaugeGroup.pos (lift a θ)⁻¹ v) = d (SpinGaugeGroup.pos r⁻¹ v) := by
  rw [cross _ r]
  rcases h.transition hr (adapted_lift h) with ⟨z,k,⟨_,_,ht⟩|⟨_,_,ht⟩⟩
  · rw [ht, hd.phase, hd.gauge]
  · rw [ht, hd.phase, hd.gauge, hd.j]

private theorem InvariantScalar.rotate (hd : InvariantScalar d) (h : Regular a θ)
    (k : SpinGaugeGroup) (v : Spinor) :
    d (SpinGaugeGroup.pos (lift a (SO4.mat (SpinGaugeGroup.rot k) ∘L θ))⁻¹ (SpinGaugeGroup.pos k v)) =
      d (SpinGaugeGroup.pos (lift a θ)⁻¹ v) := by
  have hr : Adapted a (SO4.mat (SpinGaugeGroup.rot k) ∘L θ) (SpinGaugeGroup.rot (k * lift a θ)) :=
    by rw [map_mul]; exact (adapted_lift h).rotate (SpinGaugeGroup.rot k)
  rw [hd.eq (h.rotate _) hr, ← cle_mul_apply, ← map_mul, mul_inv_rev,
    inv_mul_cancel_right]

private theorem InvariantScalar.continuousAt (hd : InvariantScalar d)
    {Z : Type} [TopologicalSpace Z] [Space Z] {z : Z}
    {az : Z → TwistedAlmostKahler E} {θz : Z → E →L[ℝ] E4}
    {B : Bundle Z SpinGaugeGroup} {r : Z → SpinGaugeGroup} (hr : B.SmoothFrameAt ⊤ r z)
    {v : Z → Spinor} (hv : (B.push SpinGaugeGroup.pos).SmoothSectionAt 0 v z)
    (ha : ∀ᶠ t in 𝓝 z, Regular (az t) (θz t) ∧ Adapted (az t) (θz t) (SpinGaugeGroup.rot (r t))) :
    ContinuousAt (fun t => d (SpinGaugeGroup.pos (lift (az t) (θz t))⁻¹ (v t))) z := by
  have hc : ContinuousAt (fun t => SpinGaugeGroup.pos (r t)⁻¹ (v t)) z := by
    simp_rw [map_inv]
    exact (hv.coord ((hr.push SpinGaugeGroup.pos).of_le bot_le)).continuousAt
  refine (hd.lip.continuous.continuousAt.comp hc).congr ?_
  filter_upwards [ha] with t ht
  exact (hd.eq ht.1 ht.2 _).symm

theorem distRegularOrbit_nonneg (a : TwistedAlmostKahler E) (θ : E →L[ℝ] E4) (v : Spinor) :
    0 ≤ distRegularOrbit a θ v :=
  Spinor.distRegularOrbit_nonneg _

theorem distRegularOrbit_le (a : TwistedAlmostKahler E) (θ : E →L[ℝ] E4) (v : Spinor) :
    distRegularOrbit a θ v ≤ ‖v‖ + 1 := by
  obtain ⟨y, hy, he⟩ := CalibratedOrbit.regularOrbit.closest (SpinGaugeGroup.pos (lift a θ)⁻¹ v)
  rw [distRegularOrbit, Spinor.distRegularOrbit, he]
  exact (dist_le_norm_add_norm ..).trans_eq
    (by rw [SpinGaugeGroup.norm_pos, CalibratedOrbit.regularOrbit.norm_eq_one hy])

theorem lipschitz_distRegularOrbit (a : TwistedAlmostKahler E) (θ : E →L[ℝ] E4) :
    LipschitzWith 1 (distRegularOrbit a θ) :=
  inv_reg.lipschitz _

theorem distRegularOrbit_vertical (a : TwistedAlmostKahler E) (θ : E →L[ℝ] E4) {k : SpinGaugeGroup}
    (hk : SpinGaugeGroup.rot k = 1) (v : Spinor) :
    distRegularOrbit a θ (SpinGaugeGroup.pos k v) = distRegularOrbit a θ v :=
  inv_reg.vertical _ hk v

theorem distRegularOrbit_pull (L : F →L[ℝ] E) (a : TwistedAlmostKahler E) (θ : E →L[ℝ] E4)
    (hL : L.IsInvertible) (v : Spinor) :
    distRegularOrbit (pull L a) (θ ∘L L) v = distRegularOrbit a θ v := by
  simp only [distRegularOrbit, lift, adapt_pull _ _ _ hL]

theorem Regular.distRegularOrbit_eq (h : Regular a θ)
    {r : SpinGaugeGroup} (hr : Adapted a θ (SpinGaugeGroup.rot r)) (v : Spinor) :
    distRegularOrbit a θ v = Spinor.distRegularOrbit (SpinGaugeGroup.pos r⁻¹ v) :=
  inv_reg.eq h hr v

theorem Regular.distRegularOrbit_rotate (h : Regular a θ) (k : SpinGaugeGroup) (v : Spinor) :
    distRegularOrbit a (SO4.mat (SpinGaugeGroup.rot k) ∘L θ) (SpinGaugeGroup.pos k v) = distRegularOrbit a θ v :=
  inv_reg.rotate h k v

theorem distCalibratedOrbits_nonneg (a : TwistedAlmostKahler E) (θ : E →L[ℝ] E4) (v : Spinor) :
    0 ≤ distCalibratedOrbits a θ v :=
  Spinor.distCalibratedOrbits_nonneg _

theorem distCalibratedOrbits_le (a : TwistedAlmostKahler E) (θ : E →L[ℝ] E4) (v : Spinor) :
    distCalibratedOrbits a θ v ≤ ‖v‖ + 1 :=
  le_trans (Spinor.distCalibratedOrbits_le_distRegularOrbit _) (distRegularOrbit_le ..)

theorem lipschitz_distCalibratedOrbits (a : TwistedAlmostKahler E) (θ : E →L[ℝ] E4) :
    LipschitzWith 1 (distCalibratedOrbits a θ) :=
  inv_all.lipschitz _

theorem distCalibratedOrbits_vertical (a : TwistedAlmostKahler E) (θ : E →L[ℝ] E4)
    {k : SpinGaugeGroup}
    (hk : SpinGaugeGroup.rot k = 1) (v : Spinor) :
    distCalibratedOrbits a θ (SpinGaugeGroup.pos k v) = distCalibratedOrbits a θ v :=
  inv_all.vertical _ hk v

theorem distCalibratedOrbits_pull (L : F →L[ℝ] E) (a : TwistedAlmostKahler E) (θ : E →L[ℝ] E4)
    (hL : L.IsInvertible) (v : Spinor) :
    distCalibratedOrbits (pull L a) (θ ∘L L) v = distCalibratedOrbits a θ v := by
  simp only [distCalibratedOrbits, lift, adapt_pull _ _ _ hL]

theorem Regular.distCalibratedOrbits_eq (h : Regular a θ)
    {r : SpinGaugeGroup} (hr : Adapted a θ (SpinGaugeGroup.rot r)) (v : Spinor) :
    distCalibratedOrbits a θ v = Spinor.distCalibratedOrbits (SpinGaugeGroup.pos r⁻¹ v) :=
  inv_all.eq h hr v

theorem Regular.distCalibratedOrbits_rotate (h : Regular a θ) (k : SpinGaugeGroup) (v : Spinor) :
    distCalibratedOrbits a (SO4.mat (SpinGaugeGroup.rot k) ∘L θ) (SpinGaugeGroup.pos k v) = distCalibratedOrbits a θ v :=
  inv_all.rotate h k v

theorem distCalibratedOrbits_le_distRegularOrbit (a : TwistedAlmostKahler E) (θ : E →L[ℝ] E4)
    (v : Spinor) :
    distCalibratedOrbits a θ v ≤ distRegularOrbit a θ v :=
  Spinor.distCalibratedOrbits_le_distRegularOrbit _

end Point

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [RegularModel X ⊤]
    {x : X}
variable {B : Bundle X SpinGaugeGroup}

section Static
variable {a : X → TwistedAlmostKahler E}
    {θ : Solder X E4}

omit [FiniteDimensional ℝ E] in
theorem Valid.continuousAt_distRegularOrbit (h : Valid θ.orient θ.metric a x)
    (hB : B.RegularAt ⊤ x) (hθ : (B.push SpinGaugeGroup.rot).SmoothSolderAt ⊤ θ x)
    {v : X → Spinor} (hv : (B.push SpinGaugeGroup.pos).SmoothSectionAt 0 v x) :
    ContinuousAt (fun y => distRegularOrbit (a y) (θ y) (v y)) x := by
  obtain ⟨_,_,hp⟩ := h
  obtain ⟨r,hr,he⟩ := hp.comb_frame hB hθ
  apply inv_reg.continuousAt (θz := θ) hr hv
  filter_upwards [hp.local_match, he] with _ hm he
  exact hm.regular_adapted he

omit [FiniteDimensional ℝ E] in
theorem Valid.continuousAt_distCalibratedOrbits (h : Valid θ.orient θ.metric a x)
    (hB : B.RegularAt ⊤ x) (hθ : (B.push SpinGaugeGroup.rot).SmoothSolderAt ⊤ θ x)
    {v : X → Spinor} (hv : (B.push SpinGaugeGroup.pos).SmoothSectionAt 0 v x) :
    ContinuousAt (fun y => distCalibratedOrbits (a y) (θ y) (v y)) x := by
  obtain ⟨_,_,hp⟩ := h
  obtain ⟨r,hr,he⟩ := hp.comb_frame hB hθ
  apply inv_all.continuousAt (θz := θ) hr hv
  filter_upwards [hp.local_match, he] with _ hm he
  exact hm.regular_adapted he

end Static

variable {S : Type} [TopologicalSpace S] [Space S] {s : S}
variable {o : Orientation X} {a : S → X → TwistedAlmostKahler E}
    {θ : S → Solder X E4}

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem FrameValidity.continuousAt_distRegularOrbit
    (h : FrameValidity o (fun t => (θ t).metric) a s x)
    (ho : ∀ᶠ z in 𝓝 (s, x), o z.2 = (θ z.1).orient z.2)
    (hB : B.RegularAt ⊤ x) (hθ : (B.push SpinGaugeGroup.rot).SolderFamilyAt ⊤ θ s x)
    {v : S × X → Spinor} (hv : ((B.push SpinGaugeGroup.pos).pull Prod.snd).SmoothSectionAt 0 v (s, x)) :
    ContinuousAt (fun z : S × X => distRegularOrbit (a z.1 z.2) (θ z.1 z.2) (v z)) (s, x) := by
  obtain ⟨_,_,hp⟩ := h
  obtain ⟨r,hr,he⟩ := hp.comb_frame ho hB hθ
  apply inv_reg.continuousAt (az := Function.uncurry a) (θz := Function.uncurry θ) hr hv
  filter_upwards [hp.local_match, he] with _ hm he
  exact hm.regular_adapted he

omit [FiniteDimensional ℝ E] [RegularModel X ⊤] in
theorem FrameValidity.continuousAt_distCalibratedOrbits
    (h : FrameValidity o (fun t => (θ t).metric) a s x)
    (ho : ∀ᶠ z in 𝓝 (s, x), o z.2 = (θ z.1).orient z.2)
    (hB : B.RegularAt ⊤ x) (hθ : (B.push SpinGaugeGroup.rot).SolderFamilyAt ⊤ θ s x)
    {v : S × X → Spinor} (hv : ((B.push SpinGaugeGroup.pos).pull Prod.snd).SmoothSectionAt 0 v (s, x)) :
    ContinuousAt (fun z : S × X => distCalibratedOrbits (a z.1 z.2) (θ z.1 z.2) (v z)) (s, x) := by
  obtain ⟨_,_,hp⟩ := h
  obtain ⟨r,hr,he⟩ := hp.comb_frame ho hB hθ
  apply inv_all.continuousAt (az := Function.uncurry a) (θz := Function.uncurry θ) hr hv
  filter_upwards [hp.local_match, he] with _ hm he
  exact hm.regular_adapted he

end Yamabe.Monopole.TwistedAlmostKahler

end
end OAI
