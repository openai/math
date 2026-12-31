module

public import OAI.NumberTheory.Langlands.MotionReg
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.Defs
public import OAI.NumberTheory.Langlands.TimeGroup.Cylinder
public import OAI.NumberTheory.Langlands.PlacesLocal

/-!
# Wave formula after regularized subtraction

Inputs for P2 character formula. Only field-central version packaged here;
cf. P3 for application also of non-central absolute version.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reg

open _root_.MeasureTheory TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [Wave K]

variable (K)

/-- Restricted wave as the sum of regularized local terms. -/
class Laws : Prop where
  integrable (x : PlacePt K) {f : TimeGroup K → ℂ} : CylTest f →
    Integrable (regSub x.rational f) x.symContact
  finite {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) {f : TimeGroup K → ℂ} :
    CylTest f → Set.Finite ((fun x => PlacePt.place x ι) '' {x : PlacePt K | x.reg f ≠ 0})
  field {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
      {f : ZF K ι → ℂ} (x : Place F → PlacePt K) :
    (∀ v, (x v).place ι = v) → CylTest f → (∀ a z, f (a * z * a⁻¹) = f z) →
    Wave.Lsub (KF K ι) f =
      ∑' v, (absDegree v.Comp : ℂ) * (x v).reg (extend (KF K ι) f)

end OAI.NumberTheory.Langlands.FundamentalCurve.Reg
