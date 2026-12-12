module

public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Manifolds.Bundle.SobolevEmbedding
public import OAI.Yamabe.Manifolds.Bundle.ConvexSections
import OAI.Yamabe.Manifolds.BumpExistence
import OAI.Yamabe.Sobolev.MixedBasic
public import OAI.Yamabe.RoundSphere.TopologicalSphere
public import OAI.Yamabe.Gauge.LieGroup
public import OAI.Yamabe.Continuation.ConstrainedMaps
public import OAI.Yamabe.Continuation.LocalSplitting
public import Mathlib.Topology.Homotopy.Equiv
import OAI.Yamabe.Continuation.GaugePuncture
import OAI.Yamabe.Gauge.SmoothGauges
import OAI.Yamabe.RoundSphere.BundleClassification

/-!
# Evaluating Sobolev sections in punctured coordinates

Sections (`d` etc.) of an associated vector bundle are given in
possibly discontinuous reference frames. `observe` gives their values
in coordinates of another frame, encoded by an arbitrary function `t`
to the structure group. This function acts as a section of the principal
bundle; eventually we assume this section smooth off the puncture.

Main subtlety: continuity at the puncture. Compactness of the structure
group lets us handle cases when the value there is fixed by the group.
-/

namespace OAI

open Set Topology

noncomputable section

namespace Yamabe.Continuation.RationalCohomology.Puncture

/-- Even discontinuously chosen changes of coordinates preserve
continuity at a parameter where the value is fixed by the entire
compact group. -/
private theorem rotate_fixed {Z K A : Type}
    [TopologicalSpace Z] [TopologicalSpace K] [CompactSpace K] [TopologicalSpace A]
    (rot : K → A → A) (hr : Continuous (Function.uncurry rot))
    (t : Z → K) (f : Z → A) (z : Z) (hf : ContinuousAt f z)
    (fixed : ∀ k, rot k (f z) = f z) :
    ContinuousAt (fun y => rot (t y) (f y)) z := by
  intro U hU
  change U ∈ 𝓝 (rot (t z) (f z)) at hU
  rw [fixed] at hU
  have near : ∀ᶠ a in 𝓝 (f z), ∀ k ∈ univ, rot k a ∈ U := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro k _
    apply (hr.comp continuous_swap).continuousAt (x := (f z, k))
    change U ∈ 𝓝 (rot k (f z))
    rwa [fixed]
  exact (hf.eventually near).mono fun y h => h _ trivial

open Manifolds Sobolev

set_option maxSynthPendingDepth 8

open scoped Yamabe.NormedInstances

venue X (Rn 4)

variable [CompactSpace X]
variable {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
variable {m : ℕ} [HighOrder m]

-- Realize an arbitrary value at a single point x. Use the canonical
-- local frame at x, which agrees at x with the reference frame.
omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ A] in
private theorem through_value {V : VectorBundle X A} (hV : V.Regular ⊤) (x : X) (a : A) :
    ∃ f, V.SmoothSection ⊤ f ∧ f x = a := by
  let c y := {v : A | y = x → v = a}
  have cvx (y) : Convex ℝ (c y) := by
    intro _ hu _ hv α β _ _ hab h
    rw [hu h, hv h, ← add_smul, hab, one_smul]
  have loc (y) : ∃ f, V.SmoothSectionAt ⊤ f y ∧ ∀ᶠ z in 𝓝 y, f z ∈ c z := by
    refine ⟨fun z => V.frame y z a, Bundle.smoothSectionWithin_of_coord (g := fun _ => a)
      smoothWithin_const (fun z => (V.frame y z).symm_apply_apply a), ?_⟩
    by_cases hy : y = x
    · exact Filter.Eventually.of_forall fun z hz => by dsimp only; rw [hz, hy, hV.self]; rfl
    · exact (eventually_ne_nhds hy).mono fun _ hn he => absurd he hn
  obtain ⟨f, hf, hv⟩ := hV.exists_smoothSection_mem_convex cvx loc
  exact ⟨f, hf, hv x rfl⟩

variable {K : Type} [TopologicalSpace K] [Space K] [Group K] [SmoothGroup K] [CompactSpace K]
variable (P : Bundle X K) (R : K →G (A ≃L[ℝ] A)) (t : X → K)

/-- Evaluation of an H-field in an arbitrary trivialization. -/
@[expose] public def observe (x : X) : (P.push R).SobolevSections m →ₗ[ℝ] A where
  toFun d := R (t x)⁻¹ (d x)
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul _ _ _

omit [SmoothGroup K] [CompactSpace K] in
omit [MeasurableSpace X] [BorelSpace X] in
/-- Every value is realized by a smooth section. -/
public theorem observe_surjective (hP : P.Regular ⊤) (x : X) (a : A) :
    ∃ d : (P.push R).SobolevSections m, (P.push R).SmoothSection ⊤ d.val ∧ observe P R t x d = a := by
  obtain ⟨f, hf, hx⟩ := through_value (hP.push R) x ((R (t x)⁻¹).symm a)
  refine ⟨⟨f, hf.sob (hP.push R)⟩, hf, ?_⟩
  change R (t x)⁻¹ (f x) = a
  rw [hx, ContinuousLinearEquiv.apply_symm_apply]

omit [MeasurableSpace X] [BorelSpace X] [SmoothGroup K] [CompactSpace K] in
/-- Patch local solutions of a pointwise convex constraint. -/
public theorem observe_soft (hP : P.Regular ⊤) (s : X → Set A) (cvx : ∀ x, Convex ℝ (s x))
    (loc : ∀ x, ∃ d : (P.push R).SobolevSections m, (P.push R).SmoothSection ⊤ d.val ∧
      ∀ᶠ y in 𝓝 x, observe P R t y d ∈ s y) :
    ∃ d : (P.push R).SobolevSections m, ∀ x, observe P R t x d ∈ s x := by
  let c x := R (t x)⁻¹ ⁻¹' s x
  obtain ⟨f, hf, h⟩ := (hP.push R).exists_smoothSection_mem_convex (c := c)
    (fun x => (cvx x).linear_preimage _) (fun x => by
      obtain ⟨d, hd, h⟩ := loc x
      exact ⟨d.val, hd x, h⟩)
  exact ⟨⟨f, hf.sob (hP.push R)⟩, h⟩

omit [MeasurableSpace X] [BorelSpace X] in
/-- Joint continuity of evaluation in punctured coordinates, also at
the puncture provided the particular field's value there is fixed
by the whole structure group. -/
public theorem observe_cont (hP : P.Regular ⊤)
    (b : X) (ht : P.SmoothFrameOn ⊤ t {b}ᶜ)
    (a : A) (ha : ∀ k, R k a = a)
    (d : (P.push R).SobolevSections m) (x : X) (hd : x = b → observe P R t b d = a) :
    ContinuousAt (fun p : ((P.push R).SobolevSections m) × X => observe P R t p.2 p.1) (d, x) := by
  -- Evaluation in a good local frame, jointly continuous.
  let F (p : ((P.push R).SobolevSections m) × X) := (R (P.frame x p.2)).symm (p.1 p.2)
  have cF : ContinuousAt F (d, x) := by
    have hh := (Bundle.smoothAt_iff_mixedSection (hP.push R)).mp
      (smoothAt_id (n := ⊤) (x := d)) x
    change MixedRegularity ⊤ m (fun d y => F (d, y)) d x at hh
    exact hh.continuousAt
  -- Change of frame.
  let k (y) := ((P.frame x y)⁻¹ * t y)⁻¹
  have rewrite (p : ((P.push R).SobolevSections m) × X) :
      observe P R t p.2 p.1 = R (k p.2) (F p) := by
    unfold k F
    rw [mul_inv_rev, inv_inv, map_mul]
    change R (t p.2)⁻¹ _ = R (t p.2)⁻¹ (R (P.frame x p.2) _)
    rw [ContinuousLinearEquiv.apply_symm_apply]
  simp_rw [rewrite]
  have cR : Continuous (Function.uncurry (fun g v => R g v)) :=
    ((R.smooth.comp smooth_fst).cle_apply smooth_snd).continuous
  by_cases hx : x = b
  · -- Group changes need not be continuous here.
    have eq : F (d, x) = a := (R (k x)).injective <| (rewrite (d, x)).symm.trans (by
      rw [ha]
      exact hx.symm ▸ hd hx)
    exact rotate_fixed (fun g v => R g v) cR _ F _ cF (fun _ => by rw [eq, ha])
  · have ht' : SmoothAt ⊤ (fun y => (P.frame x y)⁻¹ * t y) x :=
      ht.smoothFrameAt (isOpen_compl_singleton.mem_nhds hx)
    have ck : ContinuousAt k x := ht'.continuousAt.inv
    exact cR.continuousAt.comp₂_of_eq (ck.comp_of_eq continuousAt_snd rfl) cF rfl

end Yamabe.Continuation.RationalCohomology.Puncture

end

end OAI

namespace OAI

/-!
Gauge transformations in coordinates on the complement of a point in a topological four-sphere.
-/

noncomputable section

namespace Yamabe.Continuation.RationalCohomology.Puncture

open Manifolds Monopole Gauge Sobolev ContinuousMap
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

private abbrev Mat := Spinor →L[ℝ] Spinor

/-- Representation on endomorphisms by conjugation. -/
private abbrev changeRep : SpinGaugeGroup →G (Mat ≃L[ℝ] Mat) :=
  SpinGaugeGroup.pos.arrowGL SpinGaugeGroup.pos

private theorem change_pos (k h : SpinGaugeGroup) :
    changeRep k (SpinGaugeGroup.pos h : Mat) = (SpinGaugeGroup.pos (k * h * k⁻¹) : Mat) := by
  rw [map_mul, map_mul, map_inv]
  rfl

private def imageMap : C(GaugeGroup, Mat) where
  toFun g := SpinGaugeGroup.pos (SpinGaugeGroup.gauge g)
  continuous_toFun := (SpinGaugeGroup.pos.smooth.comp SpinGaugeGroup.gauge.smooth).cle_coe.continuous

private theorem fixed_identity (k : SpinGaugeGroup) : changeRep k (imageMap 1) = imageMap 1 := by
  change changeRep k (SpinGaugeGroup.pos (SpinGaugeGroup.gauge 1) : Mat) = (SpinGaugeGroup.pos (SpinGaugeGroup.gauge 1) : Mat)
  rw [change_pos, map_one, mul_one, mul_inv_cancel]

venue X (Rn 4)

section

variable [CompactSpace X]
variable {P : Bundle X SpinGaugeGroup} [Fact (P.Regular ⊤)] {m : ℕ} [HighOrder m]

omit [Model X (Rn 4)] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [Fact (P.Regular ⊤)] [HighOrder m] in
private theorem vert_conjugate (g : SobolevGaugeGroup P m) (k : SpinGaugeGroup) (x : X) :
    SpinGaugeGroup.gauge (SpinGaugeGroup.vert (k * g x * k⁻¹)) = k * g x * k⁻¹ := by
  apply SpinGaugeGroup.gauge_vert_of_rot_eq_one
  rw [map_mul, map_mul, map_inv, g.rot, mul_one, mul_inv_cancel]

-- Evaluate at x in coordinates given by k⁻¹.
private def framed (k : SpinGaugeGroup) (x : X) : SobolevGaugeGroup P m →ₜ* GaugeGroup where
  toFun g := SpinGaugeGroup.vert (k * g x * k⁻¹)
  map_one' := by
    apply SpinGaugeGroup.gauge_injective
    rw [vert_conjugate, map_one]
    change k * 1 * k⁻¹ = 1
    rw [mul_one, mul_inv_cancel]
  map_mul' g h := by
    apply SpinGaugeGroup.gauge_injective
    rw [map_mul, vert_conjugate, vert_conjugate, vert_conjugate]
    change k * (g x * h x) * k⁻¹ = _
    simp [mul_assoc]
  continuous_toFun :=
    SpinGaugeGroup.smooth_vert.continuous.comp
      ((continuous_const.mul (SobolevGaugeGroup.eval x).continuous).mul continuous_const)

omit [MeasurableSpace X] [BorelSpace X] in
private theorem image_framed (g : SobolevGaugeGroup P m) (k : SpinGaugeGroup) (x : X) :
    changeRep k (g.matrix x) = imageMap (framed k x g) := by
  rw [SobolevGaugeGroup.matrix_apply, change_pos]
  exact congrArg (fun z => (SpinGaugeGroup.pos z : Mat)) (vert_conjugate g k x).symm

omit [MeasurableSpace X] [BorelSpace X] in
private theorem framed_ext (t : X → SpinGaugeGroup) (g h : SobolevGaugeGroup P m)
    (e : ∀ x, framed (t x)⁻¹ x g = framed (t x)⁻¹ x h) : g = h := by
  refine SobolevGaugeGroup.ext fun x => ?_
  have he :=
    (vert_conjugate g (t x)⁻¹ x).symm.trans
      ((congrArg SpinGaugeGroup.gauge (e x)).trans (vert_conjugate h (t x)⁻¹ x))
  exact mul_left_cancel (mul_right_cancel he)

variable (P m)

omit [MeasurableSpace X] [BorelSpace X] in
private theorem exists_evaluationModel (b : X) (t : X → SpinGaugeGroup)
    (ht : P.SmoothFrameOn ⊤ t {b}ᶜ) :
    Nonempty (EvaluationModel b GaugeGroup (SobolevGaugeGroup P m) Mat ((P.push changeRep).SobolevSections m)) := by
  have good : P.Regular ⊤ := Fact.out
  obtain ⟨W, r, R, ho, cr, _, ret, equiv, _, cR, evalR⟩ := SobolevGaugeGroup.exists_retract P m
  have retg (g) : imageMap g ∈ W ∧ r (imageMap g) = SpinGaugeGroup.gauge g :=
    ret _ (SpinGaugeGroup.rot_gauge g)
  have eqv (c : SpinGaugeGroup) (A : Mat) (h : A ∈ W) :
      changeRep c A ∈ W ∧ r (changeRep c A) = c * r A * c⁻¹ := equiv c A h
  -- In particular tube membership in our chosen frame gives tube
  -- membership also in the reference frame.
  have reflect (c : SpinGaugeGroup) (A : Mat) (h : changeRep c A ∈ W) : A ∈ W := by
    have h' := (eqv c⁻¹ _ h).1
    rw [map_inv] at h'
    change (changeRep c).symm (changeRep c A) ∈ W at h'
    rwa [ContinuousLinearEquiv.symm_apply_apply] at h'
  have inside (d : (P.push changeRep).SobolevSections m)
      (hd : ∀ x, observe P changeRep t x d ∈ W) : ∀ x, d x ∈ W :=
    fun x => reflect (t x)⁻¹ _ (hd x)
  refine ⟨{
    ev := fun x => framed (t x)⁻¹ x
    ext := framed_ext t _ _
    val := observe P changeRep t
    ρ := imageMap
    encode := ⟨SobolevGaugeGroup.matrix, SobolevGaugeGroup.continuous_matrix⟩
    encode_spec := fun g x => image_framed g _ _
    cont := observe_cont P changeRep t good b ht _ fixed_identity
    RegularSection := fun d => (P.push changeRep).SmoothSection ⊤ d.val
    surj := observe_surjective P changeRep t good
    approximate_in_convex_sets := observe_soft P changeRep t good
    tube := W
    r := SpinGaugeGroup.vert ∘ r
    open_tube := ho
    mem_tube := fun g => (retg g).1
    cont_r := SpinGaugeGroup.smooth_vert.continuous.comp_continuousOn cr.continuousOn
    retract := fun g =>
      (congrArg SpinGaugeGroup.vert (retg g).2).trans (SpinGaugeGroup.vert_gauge g)
    lift := R
    lift_cont := cR.continuousOn.mono (fun d h => inside d h)
    lift_spec := ?_
  }⟩
  intro d hd x
  change SpinGaugeGroup.vert ((t x)⁻¹ * R d x * _) = SpinGaugeGroup.vert (r (changeRep (t x)⁻¹ (d x)))
  rw [evalR _ (inside d hd), (eqv _ _ (inside d hd x)).2]

end

omit [MeasurableSpace X] [BorelSpace X] in
/-- On a topological four-sphere, the Sobolev gauge group admits a locally
split map with kernel modeled by the based mapping space. -/
public theorem gauge_model [CompactSpace X] [Boundaryless X] (b : X)
    (h : RoundSphere.TopologicalSphere X)
    (P : Bundle X SpinGaugeGroup) [Fact (P.Regular ⊤)] (m : ℕ) [HighOrder m] :
    ∃ p : SobolevGaugeGroup P m →ₜ* GaugeGroup, HasLocalSections p ∧
      ∃ i : p.ker →ₜ* BasedMap b GaugeGroup, ∃ e : p.ker ≃ₕ BasedMap b GaugeGroup, ∀ a, e a = i a := by
  have good : P.Regular ⊤ := Fact.out
  obtain ⟨t, ht⟩ := h.frame_compl b good.regularOn
  obtain ⟨packet⟩ := exists_evaluationModel P m b t ht
  exact ⟨packet.ev b, packet.split, packet.model⟩

end Yamabe.Continuation.RationalCohomology.Puncture

end

end OAI
