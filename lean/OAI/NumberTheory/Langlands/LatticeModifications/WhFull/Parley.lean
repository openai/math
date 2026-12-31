module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Raw
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Shared

/-!
# From economic to official testers at the bare station

Interface extending the identification of readings on common rank-one packets:
**each packet**, at any rank, receives a comparison from the economic tester.
It preserves all tests into positive generators (`Saves`).
The raw comparisons at positive generators are by nonempty paths of foils,
so in particular they transport wages (`Desk`). At rank one the comparison
holds even at enhanced level.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull

open _root_.CategoryTheory Emission PIT Supply

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable (P : Bonus.Port K T)

open DG FullTest Licence Pair.Illum
open scoped Ac

variable (m : Seal.Mode) (Y : Mint P.heart)

/-- Evaluation at a packet, with positive domain, framing and gear. -/
structure Point where
  sheet : RollSheet P
  rank : ℝ
  live : P.V → Prop
  gear : Gear (P.A.sec m).C Y.metal.C
  frame j : live j →
    (gear.h.obj (P.earned m j) ≅ Y.up.obj (deposit P (stamp P j sheet)))

namespace Point
variable {P m Y} (x : Point P m Y)

abbrev width := x.sheet.tag.width
abbrev seen := x.gear.h
abbrev bill (j : P.V) := stamp P j x.sheet
end Point

abbrev Line := P.bill.studio.Sightline P.F.cone m Y

section
variable {P m Y}

/-- Economic packet with its legacy evaluation. -/
abbrev home (l : Line P m Y) (q : P.bill.test.Packet) : Point P m Y where
  sheet := q.val
  rank := P.bill.test.rank q
  live j := P.live j q
  gear := (Gear.ofMap (P.bill.studio.look Y P.F.cone m)).seq
    (.ofStrict (P.bill.test.atPacket _ q))
  frame j h := l.iso (P.key j) q h

variable {s : ℕ → ℕ} {π : (I → Tokens) → Prop} {e : P.Extension} {z : P.Sibling m e}

/-- Strict packet. -/
abbrev wide (w : P.Monitor s Y π z) (p : (stock P π).Packet) : Point P m Y where
  sheet := p.val
  rank := (stock P π).test.rank p
  live j := (roll P π).live j p
  gear := (Gear.ofMap w.view).seq (.ofStrict ((stock P π).test.atPacket _ p))
  frame j h := w.iso j p h

end

section
variable {m}

/-- Abbreviation of Watch at the loose tester. -/
abbrev LooseWatch (s : ℕ → ℕ) (π : (I → Tokens) → Prop) {e : P.Extension}
    (z : P.Sibling m e) :=
  Watch (S := (stock P π).testL)
    (P.F.degrees s) Y.metal ((rollL P π).post Y.up) (P.A.sec m).P.price z.seeds

variable {P Y} {s : ℕ → ℕ} {π : (I → Tokens) → Prop} {e : P.Extension} {z : P.Sibling m e}

/-- Loose packet. -/
abbrev wider (w : LooseWatch P Y s π z) (p : (stock P π).PacketL) : Point P m Y where
  sheet := p.val
  rank := (stock P π).testL.rank p
  live j := (rollL P π).live j p
  gear := (Gear.ofMap w.view).seq (.ofStrict ((stock P π).testL.atPacket _ p))
  frame j h := w.iso j p h

end

section
variable {P m Y}

/-- Comparison from x (e.g. economic) to y. -/
structure Relay (b : Bool) (x y : Point P m Y) where
  width : x.width = y.width
  rank : x.rank = y.rank
  live j : y.live j → x.live j
  raw j : y.live j → (deposit P (x.bill j) ≅ deposit P (y.bill j))
  cross j h : Cross P b _ _ (raw j h)
  saves j h : Saves x.seen y.seen (P.earned m j)
    (x.frame j (live j h)).hom (y.frame j h).hom (Y.up.map (raw j h).hom)
  enhanced (one : y.rank = 1) : ∃ i : x.seen ≅ y.seen, x.gear.Gel y.gear i ∧ ∀ j h,
    i.hom.app (P.earned m j) ≫ (y.frame j h).hom =
      (x.frame j (live j h)).hom ≫ Y.up.map (raw j h).hom

end

/-- Parley at an age. -/
structure Parley (s : ℕ → ℕ) : Prop where
  strict {Y : Mint P.heart} (y : Y.Good 1)
      {π} (a : (stock P π).Arsenal s) {e : P.Extension} (c : e.Certified)
      {m : Seal.Mode} {z : P.Sibling m e} (l : Line P m Y) (w : P.Monitor s Y π z)
      (p : (stock P π).Packet) :
    ∃ q : Joint P π, Nonempty (Relay false (home l q.left) (wide w p))
  loose {Y : Mint P.heart} (y : Y.Good 1)
      {π} (a : (stock P π).Arsenal s) {e : P.Extension} (c : e.Certified)
      {m : Seal.Mode} {z : P.Sibling m e} (l : Line P m Y) (w : LooseWatch P Y s π z)
      (p : (stock P π).PacketL) :
    ∃ q : Joint P π, Nonempty (Relay true (home l q.left) (wider w p))

class ParleyLaw : Prop where
  parley {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
      (P : Bonus.Port K T) {p s d} (h : P.x.Age P.U p s d P.F P.m) :
    Parley P s

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull
