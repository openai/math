module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Cart.Eligible
public import OAI.NumberTheory.Langlands.LatticeModifications.PerformanceRegalia
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Pigment
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Footing

/-!
# Actor patronage at wide deposits
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open PIT Supply Emission DG Wall Teller

namespace Emission.Years.Painting
variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {D ι : Type}

abbrev sheet (p : x.Painting U F m D ι) : Folio (x.machine m) D ι :=
  ⟨p.edict,p.reader,(x.stage U).hedge m F,p.bill.stamp⟩

end Emission.Years.Painting

namespace Ocarina

class PaidLaw (N : Ac.{0}) [Tensor N] [Abel N] [Measured N] : Prop where
  patron
      [Serre.Available.{0}]
      {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {R : Roster} {S : Wall.Shape R}
      {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
      {Q : Counter S F}
      {D : Deposit (m.station U F) (x.wide p m) Q}
      {b : x.Buttons} {j : ℕ → ℕ}
      {k : Bench.Cart x.scenery.bench N}
      (s : k.Sings p)
      (h : D.Fits b j)
      (c : Seal.Mode) :
      ∃ e, D.paint.sheet.Patron k Q.footing.cone c e

end Ocarina
end OAI.NumberTheory.Langlands.LatticeModifications
