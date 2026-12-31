module

public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Sky.Issued
public import OAI.NumberTheory.Langlands.LatticeModifications.Medallion.ABI
public import OAI.NumberTheory.Langlands.LatticeModifications.Sponge.Bonfire

/-! # Activation via chamber press -/

@[expose] public section

noncomputable section
open Set

namespace OAI.NumberTheory.Langlands.LatticeModifications.Permafrost

open scoped Ac
open DG Emission Exchange Borealis Pair
open Supply PIT Stereo Pair.Illum

section
variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}
  {I : Type} {U : UFrame I} {f : Starlight}
  [Serre.Available.{0}] [Db.Law]

def Table.Ample (T : Table g f U) (x y : T.Pulse) : Prop :=
  ∀ r z z' Ω δ, T.wall x y r z z' Ω δ →
    Medallion.Cap T.σ T.a T.recipe y.k x.k r z z' Ω δ

structure Table.Sky.Activated {T : Table g f U} (H : T.Sky) : Prop extends H.Cool where
  minted : Medallion.Minted T.buttons T.s T.σ T.a T.recipe T.fee
  coined {q} : H.y q → Medallion.Coined T.buttons T.s T.σ T.a T.recipe q.k H.x.k
    (T.price q) (T.price H.x) (T.cross H.x q)
  cap : ∀ q, H.y q → T.Ample H.x q
  area_add : Mask.Add T.area
  bonfire : Sponge.Bonfire (T.recd.station U T.t.face) T.recipe T.σ T.area T.rates.κ

end

class Press : Prop where
  issued {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
      {p : Nat.Primes} {l : S.Scope p} {g : Rise l Unit}
      {I : Type} {U : UFrame I} {f : Starlight}
      [Serre.Available.{0}] [Db.Law]
      {T : Table g f U} {H : T.Sky} :
    H.Activated → H.Issued

end OAI.NumberTheory.Langlands.LatticeModifications.Permafrost
