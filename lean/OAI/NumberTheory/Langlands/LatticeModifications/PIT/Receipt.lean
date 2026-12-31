module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plate

/-!
# Receipts

Coins are active columns to a token word. The official coins arise by
inserting with passive rotors and exposing a battery. A receipt for a word
uses a principal plain subword and a coin for the remainder (zero-width fees).
It represents a plate on that signed word by taking the image of the
ordinary plate under inserting the coin.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Insert
open scoped Ac

section
variable {B : Bench} {Y : B.N}

/-- Column into Y, actively. -/
abbrev Coin (B : Bench) (Y : B.N) := B.Arr (tUnit B.N) Y

/-- A carried column can be turned into a coin using active isomorphisms
from and to the unit. -/
def cash {D E : B.N} (f : Mor D (Y ⊗ₒ E))
    (inlet : Coin B D) (outlet : B.Arr E (tUnit B.N)) : Coin B Y :=
  inlet ≫ₐ B.F.map f ≫ₐ B.A.wl Y outlet ≫ₐ B.F.map (tRUnit Y).hom

def Exposes (g : Coin B Y) {D E : B.N} (f : Mor D (Y ⊗ₒ E)) :=
  ∃ i o, g = cash f i o ∧ i.IsIso ∧ o.IsIso

/-- Turned through a specified trim. -/
def TurnedVia (g : Coin B Y) {X E : B.N} (trim : Mor X (Y ⊗ₒ E)) :=
  B.rank E = 1 ∧ ∃ v : Spigot X, v.Rotor B.rank ∧ Exposes g (through trim v.val)

/-- Exposed insertion in any split-epi trim. -/
def Turned (g : Coin B Y) :=
  ∃ (X E : B.N) (p : Mor X (Y ⊗ₒ E)) (q : Mor (Y ⊗ₒ E) X),
    q ≫ₐ p = aid _ ∧ TurnedVia g p

end

variable {I : Type} {M : Machine I} {i : I}

abbrev EntryCoin (M : Machine I) (i : I) (Y : Tokens) := Coin (M.bench i) (M.V i Y)

abbrev Coins (M : Machine I) (Y : I → Tokens) := ∀ i, EntryCoin M i (Y i)

/-- Insert a coin (X,Y layer, into Z). -/
def put (M : Machine I) (i : I) (X Y Z : Tokens) (g : EntryCoin M i Y) :
    (M.bench i).Arr (M.V i X) (M.V i Z) :=
  (M.bench i).F.map (tRUnit _).inv ≫ₐ
    (M.bench i).A.wl _ g ≫ₐ
    (M.bench i).F.map ((M.book i).mul X Y Z)

/-- Official coins, also allowing the denomination zero.
-/
def Mint (M : Machine I) (i : I) (Y : Tokens) (g : EntryCoin M i Y) :=
  Turned g ∨ (Y = ∅ ∧ g.IsIso)

/-- Slip receipt. -/
structure Slip (M : Machine I) (i : I) where
  root : Tokens
  rest : Tokens
  fee : EntryCoin M i rest

namespace Slip
variable (r : Slip M i)

/-- Receipt valid as representing a word. -/
structure Valid (X : Tokens) : Prop where
  principal : Principal X r.root
  rest : r.rest = X \ r.root
  mint : Mint M i r.rest r.fee

/-- Actualization. -/
def map (X : Tokens) := put M i r.root r.rest X r.fee

end Slip

variable {p : Lamps M}

/-- Signed plate at a word with a given receipt. -/
def Plate.signed (P : Plate p) (i : I) (X : Tokens)
    (r : Slip M i) : (p i).Cut (M.V i X) :=
  ((p i).eye.map (r.map X)).push (P.cut i r.root)

/-- Vacancy test. Where positive input, coin insertion is iso to leading order.
Here without spare or marker restrictions. -/
def Vacant (s : Station I) (p : Lamps M) {Y : I → Tokens} (g : Coins M Y) :=
  ∀ (A : I → Tokens) (m : I → Marker) (R δ : ℝ), 0 < δ →
    (∀ᶠ i in s.U.f, TestWord s.F (s.K i) R (A i) (m i) ∧ Margin s.F δ (A i)) →
    Fits s A m Y →
    let f := fun i => (p i).eye.map (put M i (A i) (Y i) (A i ∪ Y i) (g i))
    Small s p m (fun i => (f i).ker.obj) ∧ Small s p m (fun i => (f i).range.quot)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
