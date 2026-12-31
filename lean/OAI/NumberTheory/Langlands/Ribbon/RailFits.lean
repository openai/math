module

public import OAI.NumberTheory.Langlands.Ribbon.Valid.NeutralHold
public import OAI.NumberTheory.Langlands.Ribbon.Rail
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fits
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Twist

/-!
# Integrality of charging by a ribbon
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Ribbon
open scoped Ac
open ArithmeticIntersections
open Arith.Bundle

variable {R : Arith} (I : Ribbon R.B) (A B C D : R.Bundle)

theorem fits_assoc :
    ((A.tensor B).tensor C).Fits (A.tensor (B.tensor C))
      (tAssoc A.gen B.gen C.gen) :=
  ⟨⟨_, map_tAssoc_hom A B C⟩, ⟨_, map_tAssoc_inv A B C⟩⟩

theorem fits_braid :
    (A.tensor B).Fits (B.tensor A) (tBraid A.gen B.gen) :=
  ⟨⟨_, map_tBraid_hom A B⟩, ⟨_, map_tBraid_inv A B⟩⟩

theorem fits_lunit :
    (R.unit.tensor A).Fits A (tLUnit A.gen) :=
  ⟨⟨_, map_tLUnit_hom A⟩, ⟨_, map_tLUnit_inv A⟩⟩

theorem fits_runit :
    (A.tensor R.unit).Fits A (tRUnit A.gen) :=
  ⟨⟨_, map_tRUnit_hom A⟩, ⟨_, map_tRUnit_inv A⟩⟩

theorem fits_interchange :
    ((A.tensor B).tensor (C.tensor D)).Fits ((A.tensor C).tensor (B.tensor D))
      (tInterchange A.gen B.gen C.gen D.gen) :=
  (fits_assoc A B (C.tensor D)).trans <|
    ((Fits.refl A).tensor <|
      (fits_assoc B C D).symm.trans <|
      ((fits_braid B C).tensor (Fits.refl D)).trans (fits_assoc C B D)).trans <|
    (fits_assoc A C (B.tensor D)).symm

abbrev holdBundle (A : R.Bundle) (x : ℝ) : R.Bundle := A.tensor (I.bun x)

abbrev genericRibbon := I.push R.genT

variable {x y z : ℝ}

theorem fits_change (h : x = y) :
    (I.bun x).Fits (I.bun y) (I.genericRibbon.changeIso h) :=
  ⟨⟨I.change x y, rfl⟩, ⟨I.change y x, rfl⟩⟩

theorem fits_mul (x y : ℝ) :
    ((I.bun x).tensor (I.bun y)).Fits (I.bun (x+y)) (I.genericRibbon.mul x y) :=
  (Fits.refl _).trans ⟨⟨(I.mul x y).hom, rfl⟩, ⟨(I.mul x y).inv, rfl⟩⟩

theorem fits_unit :
    R.unit.Fits (I.bun 0) I.genericRibbon.unit :=
  (Fits.refl _).trans ⟨⟨I.unit.hom, rfl⟩, ⟨I.unit.inv, rfl⟩⟩

theorem fits_holdMul (h : x+y = z) :
    ((I.holdBundle A x).tensor (I.holdBundle B y)).Fits (I.holdBundle (A.tensor B) z)
      (I.genericRibbon.holdMul A.gen x B.gen y z h) :=
  (fits_interchange A (I.bun x) B (I.bun y)).trans
    ((Fits.refl (A.tensor B)).tensor ((I.fits_mul x y).trans (I.fits_change h)))

theorem fits_holdUnit (h : 0 = x) :
    R.unit.Fits (I.holdBundle R.unit x) (I.genericRibbon.holdUnit x h) :=
  (fits_lunit R.unit).symm.trans
    ((Fits.refl _).tensor (I.fits_unit.trans (I.fits_change h)))

theorem budget_hold {A B : R.Bundle} {f D} (hf : A.Budget B f D) (x y : ℝ) :
    (I.holdBundle A x).Budget (I.holdBundle B y) (I.genericRibbon.holdMap f x y) D := by
  have h : (I.bun x).Integral (I.bun y) (I.genericRibbon.change x y) :=
    ⟨I.change x y, rfl⟩
  rw [← add_zero D]
  exact hf.tensor h.budget

end OAI.NumberTheory.Langlands.Ribbon
