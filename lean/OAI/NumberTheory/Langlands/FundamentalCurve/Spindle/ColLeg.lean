module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Recut
public import OAI.NumberTheory.Langlands.FundamentalCurve.SheetCol

/-!
# Columns: split-leg compatibility
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

attribute [local instance_reducible] Sheet.col

variable {X : C} (s : Sheet S X) (c d : Col)

abbrev seatBase : Mor X ((S.table s.w) s.E) := s.inc
abbrev seat : Mor (c.eval X) ((S.table s.w) (c.eval s.E)) := (s.col c).inc

/-- Entrance determined by its column legs. -/
lemma seat_leg (i) :
    (c.pack X).inc i ≫ₐ (seat s c) =
      (seatBase s) ≫ₐ (S.table s.w).map ((c.pack s.E).inc i) := by
  let p := c.pack ((S.table s.w) s.E)
  let q := (c.pack s.E).af (S.table s.w)
  change _ ≫ₐ (c.pack X).map p (seatBase s) ≫ₐ p.map q (aid _) = _
  rw [← Mor.seq_assoc,Pack.inc_map,Mor.seq_assoc,Pack.inc_map,Mor.aid_seq]
  rfl

lemma seat_one : (seat s .one) = (seatBase s) := by
  have h := seat_leg s .one ()
  change aid X ≫ₐ _ = (seatBase s) ≫ₐ (S.table s.w).map (aid _) at h
  simpa using h

/-- Legs compatible with passive move. -/
def Tied (f : Mor (c.eval X) (d.eval X)) (g : Mor (c.eval s.E) (d.eval s.E)) : Prop :=
  f ≫ₐ (seat s d) = (seat s c) ≫ₐ (S.table s.w).map g

namespace Tied

open bip

lemma left : Tied s c (c.plus d) inl inl := by
  apply (c.pack X).ext_out
  intro i
  rw [← Mor.seq_assoc, ← Mor.seq_assoc _ _ ((S.table s.w).map _),seat_leg]
  change ((c.plus d).pack X).inc (.inl i) ≫ₐ _ = _
  rw [seat_leg,Mor.seq_assoc]
  exact congrArg ((seatBase s) ≫ₐ ·) ((S.table s.w).map_seq _ inl)

lemma right : Tied s d (c.plus d) inr inr := by
  apply (d.pack X).ext_out
  intro i
  rw [← Mor.seq_assoc, ← Mor.seq_assoc _ _ ((S.table s.w).map _),seat_leg]
  change ((c.plus d).pack X).inc (.inr i) ≫ₐ _ = _
  rw [seat_leg,Mor.seq_assoc]
  exact congrArg ((seatBase s) ≫ₐ ·) ((S.table s.w).map_seq _ inr)


lemma projBoth (e : Col) {f g} (hl : Tied s c e (inl ≫ₐ f) (inl ≫ₐ g))
    (hr : Tied s d e (inr ≫ₐ f) (inr ≫ₐ g)) : Tied s (c.plus d) e f g := by
  apply bip.ext_out
  · rw [← Mor.seq_assoc,hl,← Mor.seq_assoc _ _ ((S.table s.w).map g), left, Mor.seq_assoc]
    exact congrArg ((seat s c) ≫ₐ ·) ((S.table s.w).map_seq ..)
  · rw [← Mor.seq_assoc,hr,← Mor.seq_assoc _ _ ((S.table s.w).map g), right, Mor.seq_assoc]
    exact congrArg ((seat s d) ≫ₐ ·) ((S.table s.w).map_seq ..)

@[simp] lemma zero : Tied s c d 0 0 := by simp [Tied]
@[simp] lemma id : Tied s c c (aid _) (aid _) := by simp [Tied]

lemma projLeft : Tied s (c.plus d) c fst fst := by apply projBoth <;> simp
lemma projRight : Tied s (c.plus d) d snd snd := by apply projBoth <;> simp

lemma swap (e : c.pos ≃ d.pos) :
    Tied s c d (Col.swap e X).hom (Col.swap e s.E).hom := by
  have k {A : Ac} (Y : A) (i) :
      (c.pack Y).inc i ≫ₐ (Col.swap e Y).hom = (d.pack Y).inc (e i) := by
    change _ ≫ₐ (c.pack Y).map ((d.pack Y).re e) (aid Y) = _
    rw [Pack.inc_map,Mor.aid_seq]
    rfl
  apply (c.pack X).ext_out
  intro i
  rw [← Mor.seq_assoc,k,← Mor.seq_assoc,seat_leg,seat_leg,
    Mor.seq_assoc, ← AF.map_seq,k]

variable {s c d} {f : Mor (c.eval X) (d.eval X)} {g : Mor (c.eval s.E) (d.eval s.E)}

lemma seq (h : Tied s c d f g) {e f' g'} (k : Tied s d e f' g') :
    Tied s c e (f ≫ₐ f') (g ≫ₐ g') := by
  rw [Tied, Mor.seq_assoc,k,← Mor.seq_assoc,h,Mor.seq_assoc,AF.map_seq]

lemma add (h : Tied s c d f g) {f' g'} (k : Tied s c d f' g') :
    Tied s c d (f + f') (g + g') := by
  rw [Tied, Mor.add_seq,h,k,AF.map_add,Mor.seq_add]

lemma image (h : Tied s c d f g) (K) :
    (s.col d).inc.push (f.push K) =
      (S.move s.w g).push ((s.col c).inc.push K) := by
  change (seat s d).push _ = ((S.table s.w).map g).push ((seat s c).push K)
  rw [← Mor.seq_push,h,Mor.seq_push]

variable [Abel N] [Measured N] [Measured C] [TensorMeasured C] [Booth S]
variable {K : Sb (c.eval X)}

lemma reg (h : Tied s c d f g) (hk : (s.col c).reg K) :
    (s.col d).reg (f.push K) := by
  rw [Sheet.reg,h.image]
  exact Booth.laws.regular_push _ hk

lemma eq (h : Tied s c d f g) {r} (k : g ≫ₐ r = aid _) (hk : (s.col c).reg K) :
    (s.col d).g (f.push K) = (s.col c).g K := by
  rw [Sheet.g,h.image]
  exact Recut.splitFee g r k hk

lemma recut {a : IsoA (c.eval X) (d.eval X)} (h : Tied s c d a.hom g)
    {r} (k : g ≫ₐ r = aid _) :
    Recut (s.col c) (s.col d) a (Equiv.refl _) where
  reg K := by
    change (s.col d).reg (a.hom.push K) ↔ _
    rw [Sheet.reg,h.image]
    exact Recut.splitReg g r k
  g hk := h.eq k hk

end Tied
end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
