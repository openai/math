module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse.Beacon

/-! Radiant brackets: funded at both wings, bourse-valid and settlement across the same yaw pair. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse

open scoped Ac
open PIT LongBridge Ministry Clerk Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω} {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}

open Peak Rees _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Wall

variable {R : Roster} {B : Wall.Shape R} {x y : Pod B M}

structure FundedHalf (r : PIT.Station I) (Q : Ministry.Floor r h e)
    (paint : Worth.Paint S r) (i : Sail e x)
    (w : Qty) (z : Entry I x.P.Yaw) (c : ℚ) (j : ℚ) : Prop where
  white : x.F.White z.width
  yaw : Yaw Q i.d (z.width - c • x.F.extend x.H) (i.fee z.yaw)
  fund : Fund Q paint i.d (i.fee z.yaw) w j


structure FundedRow {r : PIT.Station I} (Q : Ministry.Floor r h e)
    (paint : Worth.Paint S r) (i : Sail e x) (k : Sail e y)
    (c : ℚ) (a : Bracket x y) (j : ℚ) : Prop where
  audience : Audience r (width a) a.box
  broad : Broad e r paint (width a) j
  left : FundedHalf r Q paint i (width a) a.left c j
  right : FundedHalf r Q paint k (width a) a.right c j

variable [Serre.Available.{0}] {v : Arena B M} (Q : Ministry.Floor v.wheel h e)
  (paint : Worth.Paint S v.wheel) (i : Sail e x) (k : Sail e y)
  (q : Duo x y v)

abbrev lease (P : v.Envelope L) :=
  P.spectrum.lease Arena.Envelope.selection v.st

structure Radiance (P : v.Envelope L) : Prop where
  valid : (bourse Q i k).Valid q (lease P) P.reader
  row {b a} : Bracket.Open q b a → ∀ j ∈ Window b,
    FundedRow Q paint i k ((q.C + 1) * b) a j
  ready {b a} : Bracket.Open q b a → ∀ j ∈ Window b,
    ((booth Q i k).chest a).Ready (Worth.mass Ω) j
  pays {b b' a a'} : 0 < b → 0 < b' → Bracket.Open q b a → Bracket.Open q b' a' →
    a.left.yaw = a'.left.yaw → a.right.yaw = a'.right.yaw →
    ∀ z, (bourse Q i k).pays a a' z
  natural {b b' a a'} : Bracket.Open q b a → Bracket.Open q b' a' →
    a.left.yaw = a'.left.yaw → a.right.yaw = a'.right.yaw →
    ∀ j ∈ Window b, j ∈ Window b' →
    let R := bourse Q i k
    ∀ (z : Lots a a') m, R.base.map z ≫ₐ R.beta j m a' =
      R.beta j m a ≫ₐ (R.delta j).map z

end OAI.NumberTheory.Langlands.LatticeModifications.Lighthouse
