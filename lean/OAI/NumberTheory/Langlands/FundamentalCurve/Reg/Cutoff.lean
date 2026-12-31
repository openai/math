module

public import OAI.NumberTheory.Langlands.MotionReg
public import OAI.NumberTheory.Langlands.FieldContact
public import OAI.NumberTheory.Langlands.TimeGroup.Cylinder
public import OAI.NumberTheory.Langlands.TimeGroup.Open
public import OAI.NumberTheory.Langlands.BetaDefs

/-! # Local formulas chopping to field subgroup -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reg

open Langlands

open Filter _root_.MeasureTheory _root_.NumberField Langlands.TimeGroup _root_.Topology

/-- Archimedean cutoff constant per unit degree. -/
def cutoffConst (δ : ℝ) : ℂ :=
  2 * (digammaℝ 1 + ((∫ t in Set.Ioi δ, archDensity 1 t : ℝ) : ℂ))

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

class Cutoff : Prop where
  finite {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F} (v : FinPlace F)
      (P : Prolong K ι v.toPlace) {f : ZF K ι → ℂ} (hf : CylTest f) :
    Integrable (fun z => f z - if z.1 = 1 then f 1 else 0) (unlambda P.fieldContact) ∧
      (absDegree v.toPlace.Comp : ℂ) * P.pt.reg (extend (KF K ι) f) =
      (∫ z, f z - (if z.1 = 1 then f 1 else 0) ∂(unlambda P.fieldContact)) -
      (absDegree v.toPlace.Comp : ℂ) * (P.pt.contact.real {z | z.1 = 1 ∧ z.2 ∉ KF K ι}) * f 1
  infinite {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F} (v : InfinitePlace F)
      (P : Prolong K ι v.toPlace) {f : ZF K ι → ℂ} (hf : CylTest f) :
    Tendsto (fun δ : ℝ =>
        (∫ z in {z | δ < |z.1.toAdd|}, f z ∂(unlambda P.fieldContact)) -
        (absDegree v.toPlace.Comp : ℂ) * cutoffConst δ * f 1)
      (𝓝[>] 0) (𝓝 ((absDegree v.toPlace.Comp : ℂ) * P.pt.reg (extend (KF K ι) f)))

end OAI.NumberTheory.Langlands.FundamentalCurve.Reg
