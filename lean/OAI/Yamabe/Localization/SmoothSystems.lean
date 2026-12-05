module

public import OAI.Yamabe.Localization.EquationConstruction
public import OAI.Yamabe.Monopole.FamilyDef
import OAI.Yamabe.Monopole.SpinCorrection
import OAI.Yamabe.Monopole.CurvaturePrescription
import OAI.Yamabe.Monopole.Families
import OAI.Yamabe.Monopole.PrescriptionPullback
import OAI.Yamabe.Manifolds.Bundle.SmoothConnections
import OAI.Yamabe.Manifolds.Bundle.VectorSections
import OAI.Yamabe.Manifolds.Bundle.NonlinearMaps
import OAI.Yamabe.Manifolds.Riemannian.SmoothFamilies
import OAI.Yamabe.Manifolds.Smooth.Operations
import OAI.Yamabe.Monopole.CalibrationExistence

namespace OAI

/-! Construction of smooth systems. -/

set_option autoImplicit false
noncomputable section
open Set Filter Topology

namespace Yamabe.Localization.HybridGeometry
open Yamabe Manifolds Monopole
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

venues X E
variable {b : HybridGeometry X} {o : Orientation X}
    {P : Bundle X SO4} {θ : Solder X E4}
    {S : Type} [TopologicalSpace S] [Space S]

section Blend
-- A cutoff permits blending even when the second component is smooth
-- only on the region where needed.

variable {Z V W : Type}
    [TopologicalSpace Z] [Space Z]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {I : VectorBundle Z V} {J : VectorBundle Z W} {z : Z} {m : Z → ℝ} {U : Prop}

private theorem cutoffVA (hm : SmoothAt ⊤ m z) (hz : ¬ U → m =ᶠ[𝓝 z] 0)
    {f : Z → W} (hf : U → J.SmoothSectionAt ⊤ f z) :
    J.SmoothSectionAt ⊤ (fun y => m y • f y) z := by
  by_cases hu : U
  · exact Bundle.SmoothSectionAt.smul hm (hf hu)
  refine Bundle.SmoothSectionAt.congr_of_eventuallyEq Bundle.smoothSectionAt_zero ?_
  filter_upwards [hz hu] with y (hy : m y = 0)
  rw [hy, zero_smul]

private theorem blendNA (hm : SmoothAt ⊤ m z) (hz : ¬ U → m =ᶠ[𝓝 z] 0)
    {f g : Z → V → W} (hf : I.SmoothFiberMapAt J ⊤ f z) (hg : U → I.SmoothFiberMapAt J ⊤ g z) :
    I.SmoothFiberMapAt J ⊤ (fun y v => (1 - m y) • f y v + m y • g y v) z := by
  apply Bundle.SmoothFiberMapWithin.add
  · exact Bundle.SmoothFiberMapWithin.smul_left hf (smoothAt_const.sub hm)
  by_cases hu : U
  · exact Bundle.SmoothFiberMapWithin.smul_left (hg hu) hm
  refine Bundle.SmoothFiberMapWithin.congr_of_eventuallyEq_insert Bundle.smoothFiberMapWithin_zero ?_
  rw [insert_eq_of_mem (mem_univ _), nhdsWithin_univ]
  filter_upwards [hz hu] with y (hy : m y = 0)
  funext v
  rw [hy, zero_smul]

end Blend

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
public theorem RegularFamily.evolve {c : S → HybridGeometry X} {θ : S → Solder X E4}
    (h : RegularFamily o c)
    (hp : P.Regular ⊤) (hθ : P.SolderFamily ⊤ θ)
    (hg : ∀ z, (θ z).metric = (c z).g) (ho : ∀ z, (θ z).orient = o)
    (B : ℝ) {t : S → ℝ} (ht : Smooth ⊤ t) :
    Equation.RegularFamily P (fun z => (c z).equation P (θ z) B (t z)) := by
  have ord := Equation.regularFamily_ordinary_aux hp hθ
  let m (z : S × X) := (c z.1).equationCutoff z.2
  have hm : Smooth ⊤ m := h.equationCutoff
  have hz (s : S) (x : X) (hx : ¬ 0 < (c s).σ x) : m =ᶠ[𝓝 (s, x)] 0 := by
    have hx' : (c s).σ x < 0.2 := (not_lt.mp hx).trans_lt (by norm_num)
    filter_upwards [(h.σ (s, x)).continuousAt.eventually (gt_mem_nhds hx')]
      with z (hy : (c z.1).σ z.2 < 0.2)
    exact equationCutoff_zero hy.le
  have hv (s : S) (x : X) (hx : 0 < (c s).σ x) :
      TwistedAlmostKahler.FrameValidity o (fun y => (θ y).metric) (fun y => (c y).kahlerData) s x := by
    rw [funext hg]
    exact h.almostKahler hx
  have ori (s : S) (x : X) :
      ∀ᶠ z in 𝓝 (s, x), o z.2 = (θ z.1).orient z.2 :=
    .of_forall fun z => congrFun (ho z.1).symm _

  refine ⟨ord.solder, ?_, ⟨?_, ?_⟩⟩
  · intro s x hx
    refine (ord.alpha s x hx).add (B := fun y j =>
      m (y,j) • TwistedAlmostKahler.adjust ((c y).kahlerData j) (θ y j)) ?_
    exact cutoffVA (f := fun z => TwistedAlmostKahler.adjust ((c z.1).kahlerData z.2) (θ z.1 z.2))
      (hm (s,x)) (hz s x) fun hpos =>
      (hv s x hpos).va_adjust (ori s x) (hp x) (hθ s x)
  · rintro ⟨s,x⟩ hx
    exact ((ord.prescription.eqv (s,x) hx).smul (1 - m (s,x))).add
      ((TwistedAlmostKahler.geq_prescription Calibration.coefficients_good (t s) (weightFactor B) ((c s).kahlerData x) (θ s x)).smul (m (s,x)))
  · rintro ⟨s,x⟩ hx
    exact blendNA (hm (s,x)) (hz s x)
      (f := fun z => (Equation.ordinary P (θ z.1)).prescription z.2)
      (g := fun z =>
        TwistedAlmostKahler.prescription Calibration.coefficients (t z.1) (weightFactor B) ((c z.1).kahlerData z.2) (θ z.1 z.2))
      (ord.prescription.smooth (s,x) hx) fun hpos =>
      (hv s x hpos).na_prescription (ori s x) Calibration.coefficients_good (hp x) (hθ s x)
        (ht.comp_smoothAt smoothAt_fst) smoothAt_const

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
public theorem RegularFamily.equation {c : S → HybridGeometry X} (h : RegularFamily o c)
    (hp : P.Regular ⊤) (hθ : P.SmoothSolder ⊤ θ)
    (hg : ∀ z, θ.metric = (c z).g) (ho : θ.orient = o)
    (B : ℝ) {t : S → ℝ} (ht : Smooth ⊤ t) :
    Equation.RegularFamily P (fun z => (c z).equation P θ B (t z)) :=
  h.evolve hp (θ := fun _ => θ)
    (fun _ x => Solder.RegularFamilyWithin.const (hθ x)) hg (fun _ => ho) B ht

omit [MeasurableSpace X] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] in
public theorem Regular.associatedEquation (h : b.Regular o)
    (hp : P.Regular ⊤) (hθ : P.SmoothSolder ⊤ θ)
    (hg : θ.metric = b.g) (ho : θ.orient = o)
    (B t : ℝ) :
    b.AssociatedEquation o P (b.equation P θ B t) B t := by
  have hf := (h.const (P := ℝ)).equation hp hθ (fun _ => hg) ho B
    (t := fun _ => t) smooth_const
  exact ⟨Equation.RegularFamily.apply hf 0 hp, ho, hg, rfl⟩

end Yamabe.Localization.HybridGeometry

end
end OAI

namespace OAI

/-! Construction of smooth systems. -/

set_option autoImplicit false
public section
open Set Filter Topology

namespace Yamabe.Localization.HybridGeometry
open Yamabe Manifolds Monopole
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

venues X E
variable {b : HybridGeometry X} {o : Orientation X}
    {P : Bundle X SO4} {θ : Solder X E4}
    {S : Type} [TopologicalSpace S] [Space S]

end Yamabe.Localization.HybridGeometry

end

end OAI
