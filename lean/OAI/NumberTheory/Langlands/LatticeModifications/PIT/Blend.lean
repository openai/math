module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plate

/-!
# Mixed products

Lattice multiplication with plates from the earlier word. We compute the
rectangle in a lamp using a cover. This applies at will to an earlier-word
cut, with the later-word cut required to be "free" (passive in the sense of
having covers anywhere).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
open scoped Ac

namespace Lamp
variable {B : Bench} (p : Lamp B) {X Y : B.N}

/-- A cut is free to get a cover in any bank. -/
def Free (U : p.Cut X) : Prop :=
  ∀ r, B.S.Bank r → ∃ f : B.Arr X X, (p.eye.map f).range = U ∧ B.s.Supports r f

/-- Rectangle of two cuts, calculated by covering the second and acting on
the first. If the first is free, the cover will be immaterial (rich setting). -/
def rectangle (U : p.Cut X) (V : p.Cut Y) : p.Cut (X ⊗ₒ Y) := by
  classical
  exact if h : ∃ f : B.Arr Y Y, (p.eye.map f).range = V then
    (p.eye.map (B.A.wl X h.choose)).push (p.wr U Y)
  else ⊥

end Lamp

variable {I : Type} {M : Machine I} {p : Lamps M}

/-- Product of plates evaluated on a specific concatenation. -/
def Plate.product (P Q : Plate p) (i : I) (A B C : Tokens) : (p i).Cut (M.V i C) :=
  ((p i).eval.map ((M.book i).mul A B C)).push
    ((p i).rectangle (P.cut i A) (Q.cut i B))

variable (s : Station I)

/-- Plate is free on plain marks. -/
def OrdFree (x : Qty) (P : Plate p) : Prop :=
  ∀ A m, OrdMark s x A m → ∀ᶠ i in s.U.f, (p i).Free (P.cut i (A i))

/-- Product estimate. Used with ordinary freeness of P. -/
def OrdBlend (x y : Qty) (P Q R : Plate p) : Prop :=
  ∀ A B m k, OrdMark s x A m → OrdMark s y B k → Fits s A m B →
    Ble s p m
      (fun i => P.product Q i (A i) (B i) (A i ∪ B i))
      (fun i => R.cut i (A i ∪ B i))

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
