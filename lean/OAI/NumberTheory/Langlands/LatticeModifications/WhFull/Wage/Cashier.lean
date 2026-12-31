module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Wage.Ledger
public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Raw
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Shared
public import OAI.NumberTheory.Langlands.LatticeModifications.LooseSeed

/-!
# Cashier

Redemption for viewers in the two strict-seed presentations
(strict or loose tester).
See sibling Vendor for Loose-Loose.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Wage

open _root_.CategoryTheory DG Emission PIT Supply FullTest

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
  {P : Bonus.Port K T} {c : Seal.Mode}

namespace Reader
variable (r : Reader P c)

def Ample : Prop := ∀ p, r.live p → Amber P r.loose (r.stamp p)

def Warranted (w : Word P) (γ : r.root ≅ gen P c w) : Prop :=
  r.Redeems w γ ∧ r.Ample

end Reader

section

variable (P)

/-- Watch for the Loose tester with strict seeds. -/
abbrev watchL (s : ℕ → ℕ) (Y : Mint P.heart) (π : (I → Tokens) → Prop) {e : P.Extension}
    (z : P.Sibling c e) :=
  Licence.Watch (S := (stock P π).testL)
    (P.F.degrees s) Y.metal ((rollL P π).post Y.up) (P.A.sec c).P.price z.seeds

variable {P}
variable {Y : Mint P.heart} {s : ℕ → ℕ} {π : (I → Tokens) → Prop}
  {e : P.Extension} {z : P.Sibling c e}

abbrev reader (w : P.Monitor s Y π z) (j : P.V) : Reader P c where
  loose := false
  Y := Y
  root := P.earned c j
  Site := (stock P π).Packet
  rank := (stock P π).test.rank
  live := (roll P π).live j
  stamp p := stamp P j p.val
  see := w.seen
  frame := w.iso j

abbrev readerL (w : watchL P s Y π z) (j : P.V) : Reader P c where
  loose := true
  Y := Y
  root := P.earned c j
  Site := (stock P π).PacketL
  rank := (stock P π).testL.rank
  live := (rollL P π).live j
  stamp p := stamp P j p.val
  see := w.seen
  frame := w.iso j

end

variable (P) in
structure Cashier (s : ℕ → ℕ) : Prop where
  strict {Y π c e} {z : P.Sibling c e} (w : P.Monitor s Y π z) (j : P.V)
    (y : Y.Good 1) (a : (stock P π).Arsenal s) (cert : e.Certified) :
    (reader w j).Warranted (P.key j) (Iso.refl _)
  loose {Y π c e} {z : P.Sibling c e} (w : watchL P s Y π z) (j : P.V)
    (y : Y.Good 1) (a : (stock P π).Arsenal s) (cert : e.Certified) :
    (readerL w j).Warranted (P.key j) (Iso.refl _)

class CashierLaw : Prop where
  cashier {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
    (P : Bonus.Port K T) {p s d} (h : P.x.Age P.U p s d P.F P.m) :
    Cashier P s

/-! ## One-test availability and interior currency in the Loose presentation -/

variable {s : ℕ → ℕ} {π : (I → Tokens) → Prop}

lemma widthL (i : P.VL) (x) :
    (P.plateL i x).tag.width = i.val.width + x.tag.width := by
  change 0 + i.val.width + x.tag.width = _
  rw [zero_add]

lemma viable (h : PairLL P s π) (i : P.VL) (y) (white : P.F.White y) :
    ∃ x : (stock P π).Packet, (P.plateL i x.val).tag.width = y ∧
      (rollLL P π).live i (Stock.wider x) ∧ (stock P π).test.rank x = 1 := by
  have w : i.val.width + (y - i.val.width) = y := add_sub_cancel ..
  obtain ⟨x,e,r,l⟩ := h.realize Unit (fun _ => i) (y - i.val.width)
    (white.supports.sub i.property.supports)
    (fun _ => w.symm ▸ white)
  exact ⟨x,by rw [widthL,e,w],l (),r⟩

lemma inside (h : PairLL P s π) (i : P.VL) (x : (stock P π).PacketL)
    (p : ∀ c ∈ P.F, 0 < (P.plateL i x.val).tag.width c) :
    (rollLL P π).live i x :=
  h.inside _ _ (by rwa [widthL] at p)

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Wage
