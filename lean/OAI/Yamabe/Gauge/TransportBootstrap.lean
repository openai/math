module

public import OAI.Yamabe.Manifolds.Bundle.SobolevEmbedding
public import OAI.Yamabe.Manifolds.Bundle.MixedConnections
public import OAI.Yamabe.Manifolds.Boundary
public import OAI.Yamabe.Gauge.TransportEstimate
import OAI.Yamabe.Sobolev.MixedBasic
import OAI.Yamabe.Sobolev.MixedGradients
import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.Manifolds.Bundle.GaugeTransform
import OAI.Yamabe.Manifolds.SmoothWithin.PartialDerivative

namespace OAI

/-!
# A bootstrap criterion for transport equations

Matrix unknowns `u` are sections of a vector bundle, depending on parameters `p`.
In each fixed local frame, assume an equation

    D u = C(p) u

holds throughout a neighborhood, for all solutions. Here `C` is affine in
parameters and a smooth family with Sobolev spatial regularity of order `m`.

* `Bootstrap.regular` batches many bootstrap steps: starting with a solution of
  class C¹⁶, it has Sobolev regularity `m+1`.
* `Bootstrap.estimate` assumes solutions are pointwise bounded uniformly over
  parameters. It gives control in Sobolev `m+1` via the abstract Estimate
  criterion in the imported file.

For both we use a scaling trick: the data `(r, r•p, a•u)`, with the last entry
of Sobolev order m, determines `r•a•u` continuously in order m+1. Moreover this
continuous lift works on the closure of this set. This follows by mixed regularity calculus:
family `r•a•u` has a formula for its spatial derivative in terms of these data
which also holds for limits; now use the local criterion for Sobolev regularity
in terms of that of the derivative.
-/

noncomputable section

namespace Yamabe.Gauge.Proper

open Manifolds Sobolev Filter Topology
open Set (univ)
open scoped Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

sobModels X E
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [FiniteDimensional ℝ F] in
private theorem diff_smul (r : ℝ) (f : X → F) (x : X) :
    diff (r • f) x = r • diff f x :=
  fderivWithin_const_smul_field (f := f ∘ inverseCoord x) r (uniqueDiffOnLeaves_univ.uniqueDiffWithinLeaf (Set.mem_univ x))

variable {Q : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

omit [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [FiniteDimensional ℝ F] in
private theorem continuous_partial {f : Q → X → F} {q : Q} {x : X}
    (hf : SmoothAt 1 (fun z : Q × X => f z.1 z.2) (q, x)) :
    ContinuousAt (fun w => diff (f w) x) q := by
  have h : SmoothWithin 1 (fun z : Q × E => (z.1, inverseCoord x z.2)) (Prod.snd ⁻¹' leafTarget x)
      (q, coord x x) :=
    smoothWithin_fst.prodMk ((smoothWithin_inverseCoord x).comp (x := (q, coord x x)) (f := Prod.snd) smoothWithin_snd (fun _ hz => hz))
  have h' := hf.comp_smoothWithin_of_eq h (Prod.ext rfl (inverseCoord_coord_self x))
  have hd := h'.fderivWithin_right (m := 0) (by simp)
    (fun _ => uniqueDiffOn_leafTarget x) (mem_leafTarget x)
  simp only [diff, diffWithin, leafTargetOn_univ]
  exact SmoothAt.continuousAt (hd.comp (x := q) (f := fun w => (w, coord x x))
    (smoothWithin_id.prodMk (smoothWithin_const (y := coord x x)))
    (fun _ _ => mem_leafTarget x))

@[expose] public def frameDerivative (x : X) (f : X → F) (y : X) : E →L[ℝ] F :=
  (((tangentBundle X).hom (1 : VectorBundle X F)).frame x y).symm (diff f y)

variable [HasBoundaryCharts X ⊤] {m : ℕ} [HighOrder m]

private theorem closure_upgrade {f : Q → X → F} {g : Q → X → E →L[ℝ] F}
    {s : Set Q} {q : Q} {x : X} (hq : q ∈ closure s)
    (hf : MixedRegularity ⊤ m f q x) (hg : MixedRegularity ⊤ m g q x)
    (he : ∀ᶠ y in 𝓝 x, ∀ w ∈ s, frameDerivative x (f w) y = g w y) :
    MixedRegularityWithin ⊤ (m+1) f (closure s) q x := by
  have hfd : MixedRegularityWithin ⊤ m (fun w => frameDerivative x (f w)) (closure s) q x := by
    refine hg.mixedRegularityWithin.congr ?_
    rw [Set.insert_eq_of_mem hq]
    have hm := (hf.eventually.and hg.eventually).and ((continuous_snd.tendsto (q, x)).eventually he)
    filter_upwards [self_mem_nhdsWithin, hm.filter_mono nhdsWithin_le_nhds] with z hz hh
    obtain ⟨⟨hf', hg'⟩, he'⟩ := hh
    have hs : SmoothAt 1 (fun z : Q × X => f z.1 z.2) z := by
      simpa using hf'.joint (r := 1) le_top (le_trans (by decide) (high_order m))
    have hfd : ContinuousAt (fun w => frameDerivative x (f w) z.2) z.1 :=
      (ContinuousLinearEquiv.continuous _).continuousAt.comp (continuous_partial hs)
    have hgd : ContinuousAt (fun w => g w z.2) z.1 :=
      hg'.continuousAt.comp (f := fun w => (w, z.2))
        (continuousAt_id.prodMk_nhds continuousAt_const)
    exact tendsto_nhds_unique_of_frequently_eq hfd hgd
      ((mem_closure_iff_frequently.mp hz.1).mono he')
  have hd : ((tangentBundle X).hom (1 : VectorBundle X F)).MixedSectionWithin ⊤ m
      (fun w => diff (f w)) (closure s) q x := hfd
  have hf' : MixedRegularityWithin ⊤ m f (closure s) q x := hf.mixedRegularityWithin
  exact hf'.succ hd

variable [CompactSpace X]
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

@[expose] public def framed (B : VectorBundle X F) (x : X) (u : X → F) (y : X) : F :=
  (B.frame x y).symm (u y)

public structure Bootstrap (B : VectorBundle X F) (m : ℕ) (sol : P → (X → F) → Prop) : Prop where
  regular_bundle : B.Regular ⊤
  framed_eq : ∀ x : X, ∃ C : P → X → F →L[ℝ] E →L[ℝ] F,
    (∀ p, MixedRegularity ⊤ m C p x) ∧
    (∀ y (r : ℝ) p, C (r • p) y + (r-1) • C 0 y = r • C p y) ∧
    (∀ᶠ y in 𝓝 x, ∀ p u, sol p u →
      frameDerivative x (framed B x u) y = C p y (framed B x u y))

namespace Bootstrap

private abbrev Z (B : VectorBundle X F) (m : ℕ) (P : Type) := ℝ × P × B.SobolevSections m

variable {B : VectorBundle X F} {sol : P → (X → F) → Prop}

private def scaled (B : VectorBundle X F) (m : ℕ) (sol : P → (X → F) → Prop) : Set (Z B m P) :=
  cone (fun p (u : B.SobolevSections m) => sol p u.val) (ContinuousLinearMap.id ℝ _)

private def target (z : Z B m P) : X → F :=
  (z.1 • z.2.2).val

omit [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X] [FiniteDimensional
    ℝ F] [HighOrder m] [CompactSpace X] in
private theorem framed_smul (x : X) (u : B.SobolevSections m) (a : ℝ) :
    framed B x (a • u).val = a • framed B x u.val :=
  funext fun y => map_smul (B.frame x y).symm a (u y)

omit [HasBoundaryCharts X ⊤] [CompactSpace X] [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X]
    [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X] [FiniteDimensional ℝ F] in
private theorem partialFr_smul (x y : X) (u : X → F) (a : ℝ) :
    frameDerivative x (a • u) y = a • frameDerivative x u y := by
  rw [frameDerivative, diff_smul, map_smul]
  rfl

private theorem upgrade (h : Bootstrap B m sol)
    {z : Z B m P} (hz : z ∈ closure (scaled B m sol)) (x : X) :
    B.MixedSectionWithin ⊤ (m+1) target (closure (scaled B m sol)) z x := by
  have ht : MixedRegularity ⊤ m (fun w => framed B x (target w)) z x :=
    (Bundle.smoothAt_iff_mixedSection (g := fun w : Z B m P => w.1 • w.2.2) h.regular_bundle).mp
      ((smooth_iff.mpr (contDiff_fst.smul contDiff_snd.snd)) z) x
  obtain ⟨C, hC, hs, he⟩ := h.framed_eq x
  have hg : MixedRegularity ⊤ m (fun (w : Z B m P) y =>
      (C w.2.1 y + (w.1 - 1) • C 0 y) (framed B x w.2.2.val y)) z x := by
    have hCp : MixedRegularity ⊤ m (fun w => C w.2.1) z x :=
      MixedRegularity.reparam (r := fun w : Z B m P => w.2.1) (hC _) smoothAt_snd.fst
    have hCz : MixedRegularity ⊤ m (fun _ => C 0) z x :=
      MixedRegularity.reparam (r := fun _ => 0) (hC _) smoothAt_const
    have hr : MixedRegularity ⊤ m (fun w _ => w.1) z x := MixedRegularity.param smoothAt_fst
    have hu : MixedRegularity ⊤ m (fun w => framed B x w.2.2.val) z x :=
      (Bundle.smoothAt_iff_mixedSection (g := fun w : Z B m P => w.2.2) h.regular_bundle).mp smoothAt_snd.snd x
    refine MixedRegularityWithin.post (MixedRegularityWithin.prodMk (MixedRegularityWithin.prodMk hCp (MixedRegularityWithin.prodMk hr hCz)) hu)
      (g := fun t => (t.1.1 + (t.1.2.1 - 1) • t.1.2.2) t.2) ?_
    exact smooth_iff.mpr ((contDiff_fst.fst.add
      ((contDiff_fst.snd.fst.sub contDiff_const).smul contDiff_fst.snd.snd)).clm_apply contDiff_snd) _
  refine closure_upgrade hz ht hg ?_
  filter_upwards [he] with y hy
  rintro _ ⟨p, u, r, a, hu, rfl⟩
  change frameDerivative x (framed B x (r • a • u).val) y =
    (C (r • p) y + (r - 1) • C 0 y) (framed B x (a • u).val y)
  rw [hs, framed_smul, framed_smul, partialFr_smul, partialFr_smul, hy p u.val hu,
    Pi.smul_apply, smul_apply, map_smul]

private theorem step (h : Bootstrap B m sol)
    {p : P} {u : X → F} (hs : sol p u) (hu : B.SobolevSection m u) :
    B.SobolevSection (m+1) u := by
  let v : B.SobolevSections m := ⟨u, hu⟩
  have hz : (1, p, v) ∈ closure (scaled B m sol) :=
    subset_closure ⟨p, v, 1, 1, hs, by simp⟩
  have ht := ((Bundle.mixedSectionWithin_iff h.regular_bundle).mp (h.upgrade hz)).1
  have ht' := ht.self_of_nhdsWithin (Set.mem_insert _ _)
  dsimp only [target] at ht'
  rw [one_smul] at ht'
  exact ht'

omit [FiniteDimensional ℝ F] [HasBoundaryCharts X ⊤] [CompactSpace X] [FiniteDimensional ℝ E] [DimensionLEFour E]
    [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] [HighOrder m]
    in
private theorem mono (h : Bootstrap B m sol) {n : ℕ} [HighOrder n] (hle : n ≤ m) :
    Bootstrap B n sol := by
  refine ⟨h.regular_bundle, fun x => ?_⟩
  obtain ⟨C, hC, hs, he⟩ := h.framed_eq x
  exact ⟨C, fun p => MixedRegularityWithin.lower (hC p) hle, hs, he⟩

include E in
omit [HasBoundaryCharts X ⊤] in
private theorem initial {u : X → F} (hB : B.Regular ⊤) (hu : B.SmoothSection (m : ℕ∞) u) :
    B.SobolevSection m u := by
  have h : ∀ x, B.MixedSection 0 m (fun _ : ℝ => u) 0 x := by
    intro x
    apply MixedRegularityWithin.space
    rw [zero_add]
    exact hu x
  exact ((Bundle.mixedSection_iff hB).mp h).1.self_of_nhds

public theorem regular (h : Bootstrap B m sol)
    {p : P} {u : X → F} (hs : sol p u) (hu : B.SmoothSection ((16 : ℕ) : ℕ∞) u) :
    B.SobolevSection (m+1) u := by
  have hup (k : ℕ) (hk : 16 ≤ k) (hkm : k ≤ m+1) : B.SobolevSection k u := by
    induction k, hk using Nat.le_induction with
    | base => exact initial h.regular_bundle hu
    | succ k hk ih =>
      have : HighOrder k := ⟨hk⟩
      exact (h.mono (Nat.le_of_succ_le_succ hkm)).step hs (ih (Nat.le_of_succ_le hkm))
  exact hup _ (high_order _) le_rfl

public theorem estimate (h : Bootstrap B m sol)
    (hb : ∀ x, ∃ C : ℝ, ∀ p u, sol p u → ‖u x‖ ≤ C)
    {sol' : P → B.SobolevSections (m+1) → Prop}
    (hs : ∀ p u, sol' p u → sol p u.val) :
    Estimate sol' (B.lower (m+1) m) := by
  refine ⟨Bundle.compact_lower h.regular_bundle (Nat.lt_succ_self _), ?_, ?_⟩
  · intro v hv
    obtain ⟨x, hx⟩ : ∃ x, v x ≠ 0 := by
      by_contra! hx
      exact hv (HilbertSections.ext hx)
    obtain ⟨C, hC⟩ := hb x
    refine ⟨(fun u => ‖HilbertSections.eval x u‖), C, (HilbertSections.eval x).continuous.norm, norm_pos_iff.mpr hx, ?_, ?_⟩
    · intro a ha w
      simp only [map_smul, norm_smul, Real.norm_of_nonneg ha]
    · intro p u hu
      change ‖B.lower (m+1) m u x‖ ≤ C
      rw [Bundle.lower_apply h.regular_bundle (Nat.le_succ _)]
      exact hC _ _ (hs _ _ hu)
  · have hsub : cone sol' (B.lower (m+1) m) ⊆ scaled B m sol := by
      rintro _ ⟨p, u, r, a, hu, rfl⟩
      refine ⟨p, B.lower (m+1) m u, r, a, ?_, rfl⟩
      change sol p _
      rw [Bundle.lower_val h.regular_bundle (Nat.le_succ _)]
      exact hs _ _ hu
    refine ⟨(fun z => B.toSobolev (m+1) (target z)),
      ContinuousOn.mono ?_ (closure_mono hsub), ?_⟩
    · intro z hz
      exact ((Bundle.mixedSectionWithin_iff h.regular_bundle).mp (h.upgrade hz)).2.continuousWithinAt
    · intro p u r a _
      change B.toSobolev (m+1) (r • a • (B.lower (m+1) m u).val) = _
      rw [Bundle.lower_val h.regular_bundle (Nat.le_succ _)]
      exact Bundle.toSobolev_val (r • a • u)

end Bootstrap

section Pots

variable {G V : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

local notation "gl" => V →L[ℝ] V

open ContinuousLinearMap (compL)

private def commOp (ρ : Lie G →L[ℝ] gl) :
    ((E →L[ℝ] Lie G) × (E →L[ℝ] Lie G)) →L[ℝ] (gl) →L[ℝ] E →L[ℝ] (gl) :=
  let half (L : (gl) →L[ℝ] (gl) →L[ℝ] (gl)) :=
    (compL ℝ E (gl) (gl) ∘L L).flip ∘L (compL ℝ E (Lie G) (gl) ρ)
  half (compL ℝ V V V) ∘L .fst ℝ _ _ - half (compL ℝ V V V).flip ∘L .snd ℝ _ _

omit [FiniteDimensional ℝ E] [DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] [HasBoundaryCharts X ⊤] [CompactSpace X] in
private theorem affine_framed_pot (T : Bundle X G) {A : P → Connection X G}
    (ha : ∀ (r : ℝ) p, A (r • p) - A 0 = r • (A p - A 0))
    (x y : X) (r : ℝ) (p : P) :
    let C := fun p => framed ((tangentBundle X).hom 1) x (T.potential (T.frame x) (A p)) y
    C (r • p) + (r-1) • C 0 = r • C p := by
  intro C
  rw [sub_smul, one_smul, ← add_sub_assoc, add_sub_right_comm, ← eq_sub_iff_add_eq, ← smul_sub]
  unfold C framed Bundle.potential
  rw [← map_sub, ← map_sub, ← map_smul, Bundle.potentialWithin_sub_potentialWithin, Bundle.potentialWithin_sub_potentialWithin]
  rw [show A (r • p) y - A 0 y = r • (A p y - A 0 y) from congrFun (ha r p) y]
  rw [ContinuousLinearMap.comp_smul]

omit [FiniteDimensional ℝ V] [HasBoundaryCharts X ⊤] [CompactSpace X] in
/-- Construct the bootstrap datum from a transport equation in local frames. -/
public theorem Bootstrap.of_pots
    {B : VectorBundle X (V →L[ℝ] V)} (hB : B.Regular ⊤)
    (T : Bundle X G) (ρ : Lie G →L[ℝ] V →L[ℝ] V) (A : P → Connection X G)
    (hmix : ∀ p x, T.MixedConnection ⊤ m A p x)
    (ha : ∀ (r : ℝ) p, A (r • p) - A 0 = r • (A p - A 0))
    {sol : (P × P) → (X → V →L[ℝ] V) → Prop}
    (he : ∀ x, ∀ᶠ y in 𝓝 x, ∀ p u, sol p u → ∀ v : TangentFiber X,
      diff (framed B x u) y v =
        (framed B x u y).comp (ρ (T.potential (T.frame x) (A p.1) y v)) -
        (ρ (T.potential (T.frame x) (A p.2) y v)).comp (framed B x u y)) :
    Bootstrap B m sol := by
  refine ⟨hB, fun x => ?_⟩
  let C := fun p => framed ((tangentBundle X).hom 1) x (T.potential (T.frame x) (A p))
  let op := commOp (E := E) ρ
  have hC (p : P) : MixedRegularity ⊤ m C p x := hmix p x
  refine ⟨(fun p y => op (C p.1 y, C p.2 y)), ?_, ?_, ?_⟩
  · intro p
    have hp₁ : MixedRegularity ⊤ m (fun q => C q.1) p x := (hC _).reparam smoothAt_fst
    have hp₂ : MixedRegularity ⊤ m (fun q => C q.2) p x := (hC _).reparam smoothAt_snd
    exact MixedRegularityWithin.post (MixedRegularityWithin.prodMk hp₁ hp₂) (smooth_iff.mpr op.contDiff _)
  · intro y r p
    rw [← map_smul, ← map_add, ← map_smul]
    exact congrArg op (Prod.ext (affine_framed_pot T ha x y r p.1) (affine_framed_pot T ha x y r p.2))
  · filter_upwards [he x] with y hy
    intro p u hs
    apply ContinuousLinearMap.ext
    intro v
    exact hy p u hs ((tangentBundle X).frame x y v)

end Pots
end Yamabe.Gauge.Proper

end

end OAI
