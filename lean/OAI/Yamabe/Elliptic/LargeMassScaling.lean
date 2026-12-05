module

public import OAI.Yamabe.Elliptic.LargeMassBase
public import OAI.Yamabe.Manifolds.SpaceLocalDiffeomorphism
public import OAI.Yamabe.Manifolds.TorusCharts
public import OAI.Yamabe.Elliptic.FirstOrderDef
import OAI.Yamabe.Elliptic.FirstOrderFamily
import OAI.Yamabe.Manifolds.TorusBasic
import OAI.Yamabe.Manifolds.TorusFlat
import OAI.Yamabe.Manifolds.FiniteProducts
import OAI.Yamabe.Manifolds.AtlasLocalDifferential
import OAI.Yamabe.Manifolds.AtlasConstruction
import OAI.Yamabe.Manifolds.BumpExistence
import OAI.Yamabe.Manifolds.Bundle.Basic
import OAI.Yamabe.Manifolds.Bundle.Tensors

namespace OAI

/-!
## Zoom to torus

At an interior point x, choose a centered local chart φ and use bundle frames there.
In these coordinates `y` the first-order operator D becomes
`u ↦ A(y) du(y) + B(y) u(y)`. We extend A, B globally and define a rescaled
family Dᵣ on the torus:

    Dᵣ u(z) = A(r Z(z)) du(z) + r B(r Z(z)) u(z).

Z is a globally smooth function (standard coordinates
near 0). D₀ is the frozen operator, containing just the principal part at x. For r ≠ 0,
Dᵣ corresponds near 0 to r D by the coordinate change y = r z.
-/

noncomputable section
public section
namespace Yamabe.Elliptic.LargeMass

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

open Manifolds Filter Topology TopologicalSpace

variable {V W : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Local transplantation of operators, in the chosen frames at x and up to a
scalar factor. -/
@[expose] def Intertwines {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [Space Y] (P : VectorBundle X V) (Q : VectorBundle X W)
    (x : X) (φ : X → Y) (c : ℝ)
    (D : (X → V) → X → W) (D₀ : (Y → V) → Y → W) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ u : Y → V, SmoothAt 1 u (φ y) →
    D (fun p => P.frame x p (u (φ p))) y = Q.frame x y (c • D₀ u (φ y))

/-- A smooth germ extends to a global smooth function. -/
private theorem extend {Z U : Type} [TopologicalSpace Z] [Space Z] [HasSmoothBumps ⊤ Z]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {f : Z → U} {x : Z} (h : SmoothAt ⊤ f x) :
    ∃ g, Smooth ⊤ g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨b, hb, hs, he, -⟩ := HasSmoothBumps.bump (n := ⊤) (s := {y | SmoothAt ⊤ f y}) h.eventually
  refine ⟨fun y => b y • f y, ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ tsupport b
    · exact (hb y).smul (hs hy)
    apply (smoothAt_const (y := (0:U))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hy] with z hz
    change b z = 0 at hz
    simp only [hz, zero_smul]
  · filter_upwards [he] with y hy
    rw [hy, one_smul]

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Unparameterized X] [RegularModel X ⊤]
variable {P : VectorBundle X V} {Q : VectorBundle X W}
    {D : (X → V) → X → W}
    {σ : X → (E →L[ℝ] ℝ) → V → W}

/-- A centered chart at an interior point, to real coordinates. -/
theorem centered {x : X} (hx : Inside x) :
    ∃ φ : X → (Fin (Module.finrank ℝ E) → ℝ), LocalDiffeomorphismAt ⊤ φ x ∧ φ x = 0 := by
  let e := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  refine ⟨fun y => e (coord x y - coord x x), ?_, by simp⟩
  have h : LocalDiffeomorphismAt ⊤ (coord x) x :=
    ((ok_coordPatch ⊤ x).localInverseAt (RegularModel.mem ⊤ _) (by rw [tgt_coordPatch]; exact hx)).localDiffeomorphismAt
  have h' : LocalDiffeomorphismAt ⊤ (fun z => z - coord x x) (coord x x) :=
    ⟨fun z => z + coord x x, smoothAt_id.sub smoothAt_const, smoothAt_id.add smoothAt_const,
      .of_forall (fun _ => sub_add_cancel _ _), .of_forall (fun _ => add_sub_cancel_right _ _)⟩
  exact (LocalDiffeomorphismAt.cle e).comp (h'.comp h)

omit [FiniteDimensional ℝ E] [Unparameterized X] in
theorem covector_nonzero {x : X} {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {φ : X → U} (hφ : LocalDiffeomorphismAt ⊤ φ x) {ξ : U →L[ℝ] ℝ} (hξ : ξ ≠ 0) :
    ξ.comp (diff φ x) ≠ 0 := by
  intro he
  apply hξ
  refine DFunLike.ext _ _ fun v => ?_
  obtain ⟨w, rfl⟩ := (hφ.of_le le_top).diff_bijective.2 v
  exact DFunLike.congr_fun he w

variable {ι : Type} [Fintype ι]
local notation "T" => UnitAddTorus ι
local notation "F" => (ι → ℝ)

private def shrink (r : ℝ) (y : F) : T := torusQuotient (r⁻¹ • y)

private theorem shrink_sm (r : ℝ) : Smooth ⊤ (shrink (ι := ι) r) :=
  smooth_torusQuotient.comp (smooth_const.smul smooth_id)

private theorem diff_shrink (r : ℝ) (y : F) :
    diff (shrink r) y = r⁻¹ • ContinuousLinearMap.id ℝ F := by
  -- chain rule
  change diff (torusQuotient ∘ fun y => r⁻¹ • y) y = _
  rw [diff_comp smooth_torusQuotient.smoothAt (smoothAt_const.smul smoothAt_id), diff_torusQuotient,
      ContinuousLinearMap.id_comp, diff_selfModel]
  exact (r⁻¹ • ContinuousLinearMap.id ℝ F).fderiv

/-- The fixed extension of flat coordinates near 0. -/
private theorem coord_Z :
    ∃ Z : T → F, Smooth ⊤ Z ∧ ∀ r ≠ (0:ℝ), ∀ᶠ y in 𝓝 0, r • Z (shrink r y) = y := by
  obtain ⟨Z, hZ, he⟩ := extend (smoothAt_torusLog (n := ⊤) (by simp : ‖(0:T)‖ < 1 / 2))
  refine ⟨Z, hZ, ?_⟩
  intro r hr
  have h : Tendsto (fun y : F => r⁻¹ • y) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.tendsto (0:F)).const_smul r⁻¹
  have h' : Tendsto (shrink r : F → T) (𝓝 0) (𝓝 0) := by
    simpa [shrink] using (shrink_sm r (ι := ι)).continuous.tendsto 0
  filter_upwards [h'.eventually he,
    h (Metric.ball_mem_nhds (0:F) (half_pos one_pos))] with y he' hy
  rw [he', shrink, torusLog_torusQuotient (mem_ball_zero_iff.mp hy), smul_inv_smul₀ hr]

/-- Torus chart after rescaling, given a chart to real coordinates. -/
def zoomChart (φ : X → F) (r : ℝ) : X → T := shrink r ∘ φ

omit [Unparameterized X] in
theorem zoomChart_la {φ : X → F} {x} (hφ : LocalDiffeomorphismAt ⊤ φ x) {r : ℝ} (hr : r ≠ 0) :
    LocalDiffeomorphismAt ⊤ (zoomChart φ r) x := by
  have h : LocalDiffeomorphismAt ⊤ (fun y => r⁻¹ • y) (φ x) :=
    ⟨fun y => r • y, smoothAt_const.smul smoothAt_id, smoothAt_const.smul smoothAt_id,
      .of_forall (smul_inv_smul₀ hr), .of_forall (inv_smul_smul₀ hr)⟩
  exact (localDiffeomorphismAt_torusQuotient _).comp (h.comp hφ)

local notation "Coeff" => ((F →L[ℝ] V) →L[ℝ] W)
local notation "ChildIndex" => (V →L[ℝ] W)
local notation "Dual" => (F →L[ℝ] ℝ)

variable {φ : X → ι → ℝ} {x : X}

omit [Unparameterized X] in
private theorem extend_chart {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {f : X → U} (hφ : LocalDiffeomorphismAt ⊤ φ x) (hf : SmoothAt ⊤ f x) :
    ∃ g : F → U, Smooth ⊤ g ∧ ∀ᶠ y in 𝓝 x, g (φ y) = f y := by
  obtain ⟨ψ, h⟩ := hφ
  obtain ⟨g, hg, he⟩ := extend (hf.comp_of_eq h.inv_smoothAt h.left.self_of_nhds)
  refine ⟨g, hg, ?_⟩
  filter_upwards [h.smoothAt.continuousAt.eventually he, h.left] with y hy hψ
  exact hy.trans (congrArg f hψ)

private def InChart (P : VectorBundle X V) (Q : VectorBundle X W) (D : (X → V) → X → W)
    (x : X) (φ : X → F) (A : F → Coeff) (B : F → ChildIndex) : Prop :=
  ∀ᶠ y in 𝓝 x, ∀ u : F → V, SmoothAt 1 u (φ y) →
    D (fun p => P.frame x p (u (φ p))) y =
      Q.frame x y (A (φ y) (diff u (φ y)) + B (φ y) (u (φ y)))

omit [FiniteDimensional ℝ W] [Unparameterized X] in
/-- Expression for a first-order operator in a centered chart, with coefficients
extended smoothly to the entire vector space. -/
private theorem in_chart (h : FirstOrder P Q D σ) (hP : P.Regular ⊤) (hQ : Q.Regular ⊤)
    (hφ : LocalDiffeomorphismAt ⊤ φ x) (h0 : φ x = 0) :
    ∃ (A : F → Coeff) (B : F → ChildIndex), Smooth ⊤ A ∧ Smooth ⊤ B ∧
      (∀ ξ : Dual, ∀ v, principal (A 0) ξ v = σ x (ξ.comp (diff φ x)) v) ∧
      InChart P Q D x φ A B := by
  obtain ⟨A₀, B₀, hA₀, hB₀, hs, he⟩ :=
    h.frame hP (P.frame x) (Q.frame x) x Bundle.smoothFrameAt_frame Bundle.smoothFrameAt_frame φ hφ.smoothAt
  obtain ⟨A, hA, heA⟩ := extend_chart hφ hA₀
  obtain ⟨B, hB, heB⟩ := extend_chart hφ hB₀
  refine ⟨A, B, hA, hB, ?_, ?_⟩
  · intro ξ v
    rw [← h0, heA.self_of_nhds, principal_apply]
    simpa [hP.self, hQ.self] using (hs x ξ v).symm
  · filter_upwards [he, heA, heB] with y hy hAy hBy u hu
    rw [hAy, hBy]
    exact hy u hu

private def flat (a : T → Coeff) (b : T → ChildIndex) (u : T → V) (z : T) : W :=
  a z (diff u z) + b z (u z)

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
private theorem flat_family (a : ℝ → T → Coeff) (b : ℝ → T → ChildIndex)
    (ha : Smooth ⊤ (Function.uncurry a)) (hb : Smooth ⊤ (Function.uncurry b)) :
    FirstOrderFamily 1 1 (fun r => flat (a r) (b r))
      (fun r z ξ v => principal (a r z) ξ v) := by
  have hd := firstOrder_diff (X := T) (V := V)
  rw [tangentBundle_torus, Bundle.hom_one_one] at hd
  have h := hd.family.post (Q' := 1) (f := a) ha.smoothOn
  have h' := h.plus (firstOrderFamilyOn_mul (f := b) hb.smoothOn)
  rw [add_zero] at h'
  simp only [principal_apply]
  exact h'

omit [FiniteDimensional ℝ W] in
private theorem flat_injective (a : ℝ → T → Coeff) (ha : Smooth ⊤ (Function.uncurry a))
    (hi : ∀ z ξ, ξ ≠ 0 → Function.Injective (principal (a 0 z) ξ)) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ z ξ, ξ ≠ 0 → Function.Injective (principal (a r z) ξ) := by
  suffices h : ∀ᶠ r in 𝓝 (0:ℝ), ∀ z ∈ Set.univ, ∀ ξ, ξ ≠ 0 →
      Function.Injective (principal (a r z) ξ) from h.mono (fun r hr z => hr z trivial)
  apply isCompact_univ.eventually_forall_of_forall_eventually
  intro z _
  exact ((principal.continuous.comp ha.continuous).tendsto (0,z)).eventually
    (injective_open _ (hi z))

variable {A : (ι → ℝ) → ((ι → ℝ) →L[ℝ] V) →L[ℝ] W} {B : (ι → ℝ) → V →L[ℝ] W}

omit [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] [Unparameterized X] in
/-- Reading the coordinate expression in torus coordinates. -/
private theorem flat_intertwines (h : InChart P Q D x φ A B) (hφ : LocalDiffeomorphismAt ⊤ φ x)
    (h0 : φ x = 0) (Z : T → F) (r : ℝ) (hr : r ≠ 0)
    (hZ : ∀ᶠ y in 𝓝 0, r • Z (shrink r y) = y) :
    Intertwines P Q x (zoomChart φ r) r⁻¹ D
      (flat (fun z => A (r • Z z)) (fun z => r • B (r • Z z))) := by
  rw [← h0] at hZ
  filter_upwards [h, hφ.smoothAt.continuousAt.eventually hZ] with y hy hz u hu
  change SmoothAt 1 u (shrink r (φ y)) at hu
  refine (hy (u ∘ shrink r) (hu.comp ((shrink_sm r).smoothAt.of_le le_top))).trans ?_
  apply congrArg (Q.frame x y)
  rw [diff_comp hu ((shrink_sm r).smoothAt.of_le le_top), diff_shrink,
      ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id,
      map_smul]
  simp only [flat, zoomChart, Function.comp_apply, hz, smul_apply,
    smul_add, inv_smul_smul₀ hr]

omit [FiniteDimensional ℝ W] [Unparameterized X] in
/-- Zoom the operator in any centered chart. Gives:
* the symbol identification at the center,
* a smooth family on the torus,
* frozen operator at scale zero,
* local intertwining at every nonzero scale,
* persistence of symbol injectivity at small scales. -/
theorem zoom (h : FirstOrder P Q D σ) (hP : P.Regular ⊤) (hQ : Q.Regular ⊤)
    (hφ : LocalDiffeomorphismAt ⊤ φ x) (h0 : φ x = 0) :
    ∃ (A : Coeff) (DT : ℝ → (T → V) → T → W), ∃ τ,
      (∀ ξ : Dual, ∀ v, principal A ξ v = σ x (ξ.comp (diff φ x)) v) ∧
      FirstOrderFamily 1 1 DT τ ∧
      (∀ u z, DT 0 u z = A (diff u z)) ∧
      (∀ r ≠ 0, Intertwines P Q x (zoomChart φ r) r⁻¹ D (DT r)) ∧
      ((∀ ξ, ξ ≠ 0 → Function.Injective (σ x ξ)) →
        ∀ᶠ r in 𝓝 (0:ℝ), ∀ z ξ, ξ ≠ 0 → Function.Injective (τ r z ξ)) := by
  obtain ⟨A, B, hA, hB, hs, he⟩ := in_chart h hP hQ hφ h0
  obtain ⟨Z, hZ, heZ⟩ := coord_Z (ι := ι)
  let a (r : ℝ) z := A (r • Z z)
  let b (r : ℝ) z := r • B (r • Z z)
  have harg : Smooth ⊤ (fun p : ℝ × T => p.1 • Z p.2) :=
    smooth_id.fst.smul (hZ.comp smooth_id.snd)
  have ha : Smooth ⊤ (Function.uncurry a) := hA.comp harg
  have hb : Smooth ⊤ (Function.uncurry b) := smooth_id.fst.smul (hB.comp harg)
  refine ⟨A 0, _, _, hs, flat_family a b ha hb, ?_, ?_, ?_⟩
  · intro u z
    simp [flat, a, b]
  · exact fun r hr => flat_intertwines he hφ h0 Z r hr (heZ r hr)
  · intro hi
    refine flat_injective a ha ?_
    intro z ξ hξ v w heq
    simp only [a, zero_smul, hs] at heq
    exact hi _ (covector_nonzero hφ hξ) heq

end Yamabe.Elliptic.LargeMass

end

end

end OAI
