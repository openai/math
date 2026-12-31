module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Flock
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Harvest
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Rebate

/-! # Vigil ABI -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Emission Teller Wall

class VigilAPI : Prop where
  flush [Serre.Available.{0}]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R} {F : Face} {Q : Counter S F}
    {x : Years K T} {U : UFrame I} {m : T.Records}
    {p : x.Wide} {D : Deposit (m.station U F) (x.wide p m) Q}
    {b j} :
    D.Fits b j → ∀ c, D.passbook.Flush c (F.light j)
  rebate [Serre.Available.{0}]
    {I L : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R} {F : Face} {Q : Counter S F}
    {x : Years K T} {U : UFrame I} {m : T.Records}
    {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
    {π : (W.bind Z).Reindex U} {P} {c d σ} :
    W.CI → x.Bright U m F → (x.scene U F m).Ready →
    (x.scene U F m).Harvest c W (x.scenes π F m) d σ (x.sheaves π F m) →
    x.Flock π F m Q P →
    (x.scene U F m).Rebate c W (x.scenes π F m) d P σ

end OAI.NumberTheory.Langlands.LatticeModifications
