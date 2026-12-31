module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Escape
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Shot

/-!
# Charts for the two-factor escape quadrangle
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable {ι : Type} {rel : ι → ι → Prop}
variable [NeutralTensor R] {p : Bank R rel} {S : Cell rel A}
variable {Z W : Reg R}
open Link BS

namespace BS

def addSideLink (C : Reg R) (e : On A Z) :
    Link (Z ⊗ᵣ C ⊗ᵣ A) (C ⊗ᵣ A ⊗ᵣ Z) :=
  swL .. ≫ᵢ (braid .. ≫ᵢ e).before C

def addSide (F : BS ((C ⊗ᵣ A) ⊗ᵣ B)) (e : On A Z) : BS ((C ⊗ᵣ A ⊗ᵣ Z) ⊗ᵣ B) :=
  (F.widen Z).mv ((addSideLink C e).after B)

def chartL (C A B Z W : Reg R) :
    Link (C ⊗ᵣ (A ⊗ᵣ B) ⊗ᵣ Z ⊗ᵣ W)
      ((C ⊗ᵣ B ⊗ᵣ W) ⊗ᵣ A ⊗ᵣ Z) :=
  (weave .. ≫ᵢ braid ..).before C ≫ᵢ (assoc ..).symm

def chartR (C A B Z W : Reg R) :
    Link (C ⊗ᵣ (A ⊗ᵣ B) ⊗ᵣ Z ⊗ᵣ W)
      ((C ⊗ᵣ A ⊗ᵣ Z) ⊗ᵣ B ⊗ᵣ W) :=
  (weave ..).before C ≫ᵢ (assoc ..).symm

variable (F : BS (C ⊗ᵣ A ⊗ᵣ B)) (e : On A Z) (g : On B W)

lemma runL :
    ((ending (e.zip g)).see F).mv (chartL ..) =
      (ending e).see (F.fst.addSide g) := by
  simp only [Shot.see, ending, addSide, addSideLink, widen, fst, chartL, Link.zip]
  rw [← tensor_zero_zero (A := Z) (B := W)]
  rw [← mv_before, ← mv_after, ← mv_after, ← mv_after]

  rw [← mv_assoc, ← mv_unassoc (0 : BS W), ← mv_braid _ (0 : BS W)]
  routing

lemma runR :
    ((ending (e.zip g)).see F).mv (chartR ..) =
      (ending g).see (F.snd.addSide e) := by
  simp only [Shot.see, ending, addSide, addSideLink, widen, snd, chartR, Link.zip]
  rw [← tensor_zero_zero (A := Z) (B := W)]
  rw [← mv_before, ← mv_after, ← mv_after, ← mv_after]
  rw [← mv_assoc, ← mv_braid F, ← mv_after]
  routing

end BS
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
