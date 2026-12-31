module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Digit
public import Mathlib.Data.Matrix.Mul

/-!
# Scalar tiles and high/low readers

Coarse/fine product coordinates. High reader `z + A y` then fine
remainder. Low keeps remainder of z and `y - B z`. Shears are
triangular across tiers, with an extra fine shift depending only on
coarse data (to maintain full precision). Thus after coarse grading
we get single-tier readers `highTier`, `lowTier`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

/-- Scalar tile, one representative per coarse cell. -/
structure Tile (c f : ℕ) where
  rep : Digit c → Digit f

namespace Tile

abbrev Cell (c f : ℕ) := Digit c × Digit f

abbrev Word (r c f : ℕ) := Cell c f × (Fin r → Cell c f)

abbrev Tier (r n : ℕ) := Digit n × (Fin r → Digit n)

abbrev Axis (r : ℕ) := Option (Fin r)

variable {r c f n : ℕ}

def Cell.raw (x : Cell c f) : Digit (c+f) := Digit.merge c f x

def Cell.val (x : Cell c f) : ℝ := (Cell.raw x).toReal

def Cell.floor (c f : ℕ) (x : ℝ) : Cell c f :=
  (Digit.merge c f).symm (Digit.floor _ x)

@[simp] lemma Cell.raw_floor (x : ℝ) :
    Cell.raw (Cell.floor c f x) = Digit.floor _ x := Equiv.apply_symm_apply ..

lemma Cell.val_def (x : Cell c f) :
    Cell.val x = x.1.toReal + x.2.toReal / Digit.N c := Digit.toReal_merge x

def coarse (x : Word r c f) : Tier r c := (x.1.1, fun i => (x.2 i).1)


def fine (x : Word r c f) : Tier r f := (x.1.2, fun i => (x.2 i).2)

def tiers : Word r c f ≃ Tier r c × Tier r f where
  toFun x := (coarse x, fine x)
  invFun z := ((z.1.1,z.2.1), fun i => (z.1.2 i, z.2.2 i))
  left_inv _ := rfl
  right_inv _ := rfl

def rawTier : Word r c f ≃ Tier r (c+f) :=
  Equiv.prodCongr (Digit.merge c f) (Equiv.piCongrRight fun _ => Digit.merge c f)

variable (S : Tile c f)

/-- Fine remainder. -/
def top (x : Cell c f) : Digit f := x.2 - S.rep x.1

def clear : Equiv.Perm (Cell c f) where
  toFun x := (x.1,S.top x)
  invFun x := (x.1,x.2 + S.rep x.1)
  left_inv _ := Prod.ext rfl (sub_add_cancel ..)
  right_inv _ := Prod.ext rfl (add_sub_cancel_right ..)

/-- Shift by x+y/N_c in tier digits. Fine correction depends coarsely only. -/
def bend (c f : ℕ) (x y : ℝ) : Cell c f :=
  (Digit.floor c x, Digit.floor f y + Digit.floor f (Digit.N c * x))

variable (A B : Fin r → ℝ)

def highBend (y : Fin r → Cell c f) : Cell c f :=
  bend c f (A ⬝ᵥ fun i => (y i).1.toReal) (A ⬝ᵥ fun i => (y i).2.toReal)

def lowBend (z : Cell c f) : Fin r → Cell c f :=
  fun i => bend c f (B i * z.1.toReal) (B i * z.2.toReal)


def highTier (x : Tier r n) : Digit n := x.1 + Digit.floor n (A ⬝ᵥ fun i => (x.2 i).toReal)

def lowTier (x : Tier r n) : Fin r → Digit n :=
  x.2 - fun i => Digit.floor n (B i * x.1.toReal)

def highTierPerm : Equiv.Perm (Tier r n) where
  toFun x := (highTier A x, x.2)
  invFun x := (x.1 - Digit.floor n (A ⬝ᵥ fun i => (x.2 i).toReal), x.2)
  left_inv _ := Prod.ext (add_sub_cancel_right ..) rfl
  right_inv _ := Prod.ext (sub_add_cancel ..) rfl

def lowTierPerm : Equiv.Perm (Tier r n) where
  toFun x := (x.1, lowTier B x)
  invFun x := (x.1, x.2 + fun i => Digit.floor n (B i * x.1.toReal))
  left_inv _ := Prod.ext rfl (sub_add_cancel ..)
  right_inv _ := Prod.ext rfl (add_sub_cancel_right ..)

def highPerm : Equiv.Perm (Word r c f) where
  toFun x := (x.1 + highBend A x.2, x.2)
  invFun x := (x.1 - highBend A x.2, x.2)
  left_inv _ := Prod.ext (add_sub_cancel_right ..) rfl
  right_inv _ := Prod.ext (sub_add_cancel ..) rfl

def lowPerm : Equiv.Perm (Word r c f) where
  toFun x := (x.1, x.2 - lowBend B x.1)
  invFun x := (x.1, x.2 + lowBend B x.1)
  left_inv _ := Prod.ext rfl (sub_add_cancel ..)
  right_inv _ := Prod.ext rfl (add_sub_cancel_right ..)


lemma coarse_highPerm (x : Word r c f) : coarse (highPerm A x) = highTierPerm A (coarse x) := rfl

lemma coarse_lowPerm (x : Word r c f) : coarse (lowPerm B x) = lowTierPerm B (coarse x) := rfl

abbrev Kept (r c f : ℕ) := Digit f × (Fin r → Cell c f)

def high (x : Word r c f) : Digit f := S.top (highPerm A x).1

def low (x : Word r c f) : Kept r c f := (S.top x.1, (lowPerm B x).2)

def highClear : Equiv.Perm (Word r c f) :=
  (highPerm A).trans (Equiv.prodCongr S.clear (Equiv.refl _))

lemma highClear_apply (x : Word r c f) :
    S.highClear A x = ((highTier A (coarse x), S.high A x), x.2) := rfl

def lowClear : Word r c f ≃ Digit c × Kept r c f :=
  ((lowPerm B).trans (Equiv.prodCongr S.clear (Equiv.refl _))).trans (Equiv.prodAssoc ..)

lemma lowClear_apply (x : Word r c f) : S.lowClear B x = ((coarse x).1, S.low B x) := rfl

lemma low_coarse (x : Word r c f) : (fun i => ((S.low B x).2 i).1) = lowTier B (coarse x) := rfl

lemma high_fine : ∃ shift : Tier r c → Digit f, ∀ x : Word r c f,
    S.high A x = highTier A (fine x) + shift (coarse x) := by
  refine ⟨fun z => Digit.floor f (Digit.N c * (A ⬝ᵥ fun i => (z.2 i).toReal))
    - S.rep (highTier A z), fun x => ?_⟩
  rw [← add_sub_assoc, highTier, add_assoc]
  rfl

end Tile
end OAI.NumberTheory.Langlands.GaloisReciprocity
