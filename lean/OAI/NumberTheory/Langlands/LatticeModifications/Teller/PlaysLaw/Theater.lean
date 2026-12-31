module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Passbook.Play
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.AngleAPI

/-! # Annual theatre: fitting deposits play -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller

open Emission Supply Wall
open scoped NNRat

class PlaysLaw : Prop where
  plays [Serre.Available.{0}]
      {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
      {R : Roster} {S : Wall.Shape R}
      {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records} {p : x.Wide}
      {Q : Counter S F} {D : Deposit (m.station U F) (x.wide p m) Q}
      {b : x.Buttons} {j : ℕ → ℕ} :
    D.Fits b j →
    @Scene.Passbook.Plays _ _ _ _ (inferInstanceAs (Module ℚ≥0 Q.E))
      D.passbook (F.light j)

end OAI.NumberTheory.Langlands.LatticeModifications.Teller
