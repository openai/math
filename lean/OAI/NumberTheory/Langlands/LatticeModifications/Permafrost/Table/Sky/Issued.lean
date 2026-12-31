module

public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Bivouac
public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Cool
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis.Arctic
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.StepBank

public import OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table.Weir

/-! # Economic issuance for a chamber -/

@[expose] public section

noncomputable section
open Set

namespace OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table

open scoped Ac
open DG Emission Exchange Borealis Pair
open Supply PIT Stereo Pair.Illum
variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p₀ : Nat.Primes} {l₀ : S.Scope p₀} {g : Rise l₀ Unit}
  {I : Type} {U : UFrame I} {f : Starlight}
  [Serre.Available.{0}] [Db.Law]

variable {T : Table g f U}

structure Sky.Issued (H : T.Sky) : Prop extends H.Cool where
  spool : Nonempty (Spool f U)
  x (e : Spool f U) : Nonempty (T.X e)
  y (e : Spool f U) : Nonempty (T.Y e)
  xp (e : Spool f U) : Nonempty (T.XP e H.x)
  yp (e : Spool f U) {p} : H.y p → Nonempty (T.YP e p)
  plays {e} (x : T.X e) (y : T.Y e) : (T.pair x y).Plays (stepBank U _)
  playsX {e} (u : T.XP e H.x) (y : T.Y e) : (T.pairX u y).Plays (stepBank U _)
  playsY {p e} : H.y p → ∀ (x : T.X e) (v : T.YP e p),
    (T.pairY x v).Plays (stepBank U _)
  pullX {e} (x : T.X e) (y : T.Y e) (u : T.XP e H.x) {i k}
      (j : y.Eye) (σ : Slip x u i k) (ω) :
    (y.hall.wire j ◁ₐ σ.incl).pull ((T.pair x y).ker j i ω) =
      (T.pairX u y).ker j k ω
  pullY {p e} : H.y p → ∀ (x : T.X e) (y : T.Y e) (v : T.YP e p) {j k}
      (σ : Slip y v j k) (i : x.Eye) (ω),
    (σ.incl ▷ₐ x.hall.wire i).pull ((T.pair x y).ker j i ω) =
      (T.pairY x v).ker k i ω
  cap {p e} : H.y p → ∀ (x : T.X e) (y : T.Y e)
      (u : T.XP e H.x) (v : T.YP e p) {i k j l} (σ : Slip x u i k) (τ : Slip y v j l)
      (ω δ), T.wall H.x p (j.w + i.w) (u.rate k) (v.rate l) ω δ →
    maskCost ω ((T.pair x y).ker j i)
      ((y.hall.wire j ◁ₐ σ.incl).range ⊔ (τ.incl ▷ₐ x.hall.wire i).range) ≤ δ
  flames {e} (x : T.X e) (y : T.Y e) :
    ∃ w v, x.allows w ∧ T.G.White v ∧ (∀ i ∈ T.G, 0 < v i) ∧
      Fires x y (T.pair x y) T.area T.rates.κ (T.m + T.m) w v
  dayX : Daytime f U T.F T.recd T.c T.s
  dayY : Daytime f U T.G T.recd T.c T.s
  nightX : Nighttime f U T.F T.recd T.c H.x.k T.a T.s
  nightY {p} : H.y p → Nighttime f U T.G T.recd T.c p.k T.a T.s

end OAI.NumberTheory.Langlands.LatticeModifications.Permafrost.Table
