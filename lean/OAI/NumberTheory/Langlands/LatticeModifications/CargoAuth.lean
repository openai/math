module

public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Standing
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Season
public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Lease
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Mountain.Levy
public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.GoldMint

/-!
# Costumes and terminal receipts

Fee credentials for ordinary terminal service.
Season limit extension (via density) handled later and elsewhere.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

set_option autoImplicit false

open Lander Author Clearance
open ArithmeticShtukas Mountain MGL
open scoped Ac

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}
  [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {v : Vox R p C} {x : Tape P v} {b : Album x U}
  [Serre.Available.{0}] [MintLaw] [HaveLocale]

open Wall AG AG.Space

variable
    [ChowBM l.ground.k] [Biv (Space l.ground.k)] [Good (pt l.ground.k)]
    [MarkActionLaws p l.ground.k S.n S.Emb] [WTProgram (l.roster Unit)]
    [Orientation l.ground.k] [ChainOrientation p l.ground.k S.n S.Emb]
    [TileOrientation p l.ground.k S.n S.Emb]

structure Persona.Voucher (a : Persona b y) (B : BoxOffice.Board) (o : Thermo a.twin)
    (r : b.Streets) (A : Set (AutoSpace S.n F)) (V : Set (Offset S.n F)) (c : ℝ)
    (X : Award (b.crew r) U a.m a.twin.fx l.Weight)
    (Y : Award (b.crew r) U a.m a.twin.fy l.Weight) : Prop where
  left : Levy o.X {w | l.Bank w} c X
  right : Levy o.Y {w | l.Bank w} c Y
  tenancy : a.Tenancy B r X Y
  compact : IsCompact (closure A)
  clear (Ω : Worth.Mask S) : 0 < Worth.mass Ω Ω →
    ↑Ω ⊆ V → Gold.Clear l A Ω

def Lander.Tape.CargoAuth (x : Tape P v) (H : Fleet R p) (B : BoxOffice.Board) : Prop :=
  ∀ {I : Type} {U : UFrame I} {y} {b : Album x U}, b.H = H →
    ∀ (a : Persona b y) D o, a.Standing D o → ∀ r A V c X Y,
      a.Voucher B o r A V c X Y →
      Merchant o (b.crew r) U a.m a.grant (l.season A V) c X Y

end OAI.NumberTheory.Langlands.LatticeModifications
