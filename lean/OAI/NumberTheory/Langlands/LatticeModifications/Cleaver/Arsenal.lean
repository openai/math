module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar.Die
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Collar.Collateral

/-! # Arsenal criterion -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
open PIT Supply Wall Cache Emission Peak Rees Teller _root_.CategoryTheory

namespace Collar
variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {F G : Face} {m : T.Records} {p : x.Wide}
    {r : Roster} {S : Wall.Shape r}
variable [Serre.Available.{0}]
variable {h : Perch x U F G m} {D : Collar h p S}
variable {b : x.Buttons} {n : ℕ → ℕ}
variable [DG.RoofLaw]

variable (D b n) in
structure Arsenal : Prop where
  file : D.CanFile b n
  issue {Z : Type} [GeneralizedBooleanAlgebra Z] {t : Trolley h Z} {u : h.Hull Z}
      {e : D.Receivers} {w : D.Gears b n} {d : D.Die t} :
    Collateral t u → d.Retained w → e.OK →
    Nonempty (Clasp e w t u d.B d.margin d.aperture)

end Collar
/-- Aperture-independent authority at each equipped collar. -/
class ArsenalLaw : Prop where
  armed [Serre.Available.{0}] [DG.RoofLaw]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {F G : Face} {m : T.Records} {p : x.Wide}
    {r : Roster} {S : Wall.Shape r}
    {h : Perch x U F G m} {D : Collar h p S}
    {b : x.Buttons} {n : ℕ → ℕ} :
    D.Equipped b n → D.Arsenal b n
end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
