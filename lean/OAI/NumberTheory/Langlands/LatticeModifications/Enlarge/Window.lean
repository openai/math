module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Strict
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Frame.Chosen
public import OAI.NumberTheory.Langlands.LatticeModifications.Markhouse.Legacy
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Extension.Full
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Coin
public import OAI.NumberTheory.Langlands.Mor.Regular

/-!
# Window: availability of a coefficient expansion

API. Focus on the strict official tester at a Port.
Take a policy π, e.g. Last. We enlarge the coefficients.
Seed edges are enlarged only within quota (π-limited vertices).

See CloseWindow for supply.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Enlarge.Window

open Licence DG Emission Lab FullTest

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable (P : Bonus.Port K T) (s : ℕ → ℕ) (π : (I → Supply.Tokens) → Prop)

/-- Our quota on seed vertices. -/
abbrev admitted (x : P.V) : Prop := π x.val.w

/-- Enlarge on quota. -/
abbrev stamp (b : Boosts P) : Stamp (studio P π) :=
  (strictBore P π b).quota (admitted P π)

/-- Optional criterion for the Db mint. -/
def YearSplit (b : Boosts P) : Prop :=
  ∀ i, ∀ ⦃x y : (b i).H.C⦄ (f : Mor x y), f.Epic → f.SplitEpi

/-- The ultraproduct mint. Available even without YearSplit.
Its qualification as Tails is `Heart.stepTails`. -/
abbrev reserve [Db.Law] [BUP.Law] [P.U.CI] (b : Boosts P) :
    Mint (stamp P π b).heart :=
  Heart.stepCoin P.U (fun i => (b i).H)

/-- Credentials at specific choices, in addition to the general
credentials in Warrants below. Receipt includes profit for
the larger presentation, and availability of a posting. -/
structure Expansion {c : Seal.Mode} {e : P.Extension}
    (z : P.Sibling c e) (b : Boosts P) : Prop where
  original : Profit (P.F.degrees s) (studio P π) (P.F.light s) c (P.A.sec c) z.seeds
  resolvesOld : z.seeds.Resolves (P.seed.onMap (admitted P π))
  receipt : Receipt (stamp P π b) (P.F.degrees s) (P.F.light s) c (P.A.sec c) z.seeds
  resolvesNew : ((stamp P π b).inventory (orthant _) c).Resolves
    ((stamp P π b).seed.onMap (admitted P π))

/-- System and enlargement credentials. -/
structure Warrants : Prop where
  regalia : Markhouse.Regalia P s π
  domestic : P.bill.studio.Valid P.F.cone (P.F.light s)
  official : ∃ e : P.Extension, e.Certified ∧ Bonus.Port.Extension.Full P e s
  valid : P.Valid
  sound : (strict P π).Sound
  good (b : Boosts P) : (stamp P π b).Good 1
  expand {c : Seal.Mode} {e : P.Extension} (he : e.Certified)
    (z : P.Sibling c e) (b : Boosts P) :
    Expansion P s π z b
  coin [Db.Law] [BUP.Law] [P.U.CI] (b : Boosts P) (h : YearSplit P b) :
    (stamp P π b).heart.coin.Tails


variable {P s π}

/-- Match through the specific annual comparison. -/
abbrev Warrants.matching (w : Warrants P s π) (b : Boosts P) :
    (stamp P π b).Matches :=
  (strict P π).matching b w.valid w.sound

end Enlarge.Window

end OAI.NumberTheory.Langlands.LatticeModifications
