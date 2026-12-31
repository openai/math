module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Canon
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Tape.Packed
public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Service
public import OAI.NumberTheory.Langlands.LatticeModifications.Bay.Stock

/-!
# Calling the canon

Use with suitable global economic service and authority. This is
our sender layer simultaneously activating all jubilees at any
eligible era (`Year.Live`) in this episode setting (`Tape`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open CategoryTheory.Langlands

open Wall Supply

open Lander Author Filter
open scoped Ac

class CallKit [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}] : Prop where
  canon {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
      {p : Nat.Primes} {l : S.Scope p}
      {A : Ac.{0}} [Tensor A] {E : Costumer A} {s : Script} {T : Plate l E s}
      {L : LabelKit} {R : RateAtlas L}
      {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
      [LocalCore C] [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
      {V : Vocalist R p C} {x : Tape T V.vox}
      {c : Census} {g : Sovereign} {H : Fleet R p} {dim} :
    c.Basic → g.Reigns → g.Vantage →
    H.Rigorous → Worth.Service H l g → Bay.Stock H l →
    x.Packed H (c.emblem l) dim →
    (∀ {I : Type} {U : UFrame I} (b : Album x U), b.H = H → U.CI →
      1 ≤ b.W → (∀ i, b.W ≤ b.e i) → Tendsto b.e U.f atTop → b.Folio (c.emblem l)) →
    Canon x H c g

end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
