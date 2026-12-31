module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dusk.Dusk
public import OAI.NumberTheory.Langlands.LatticeModifications.Vestibule.Site

/-! Taking the recording right at the given sample. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Dusk

open CategoryTheory.Langlands
open ArithmeticIntersections Arith FundamentalCurve ArithmeticShtukas GlobalLanglandsGroup

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable [HaveSun] [GenericKit.{0}]
variable (W : Vestibule S) (T : Tower W.B) [T.ProductLaws]
variable (d : Donor T.K) [(W.B.prime d.p).Central]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [TensorMeasured (FG C)] [Subsingleton (Eval C)]

inductive Seated :
    SkySample (W.B.prime d.p) C → (V : TFun W.B.R.N (FB C)) →
      Vocal (W.f.rep.seq V.core) (W.fiber d.p d.eval) → Take d V → Prop
  | mk (x : W.Spot d.p d.eval C) (g : Take d x.sample.projection)
      (hc : Bandstand.Concert T W.f d x.sample g.still g.cantata) :
      Seated x.sample x.sample.projection (W.f.lift.vocal x.sample) g

end OAI.NumberTheory.Langlands.LatticeModifications.Dusk
