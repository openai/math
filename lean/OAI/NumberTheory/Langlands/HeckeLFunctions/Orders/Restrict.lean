module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.OrdersDefs
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.FracRestrict

/-! # Restriction of orders -/

@[expose] public section
noncomputable section
open CategoryTheory OAI.NumberTheory.Langlands.FundamentalCurve.Sites
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Orders

variable {k : Type} [CommRing k] {D E : Display k} {P : Type}
  (L : Orders E P) (F : DisplayMap D E)

/-- Restrict orders along a map of displays. -/
def restrict : Orders D P where
  S := L.S
  support := L.support
  patch s := (L.patch s).restrict F
  ideal s p := (L.ideal s p).restrict F

variable [AddCommGroup P] [Module ℝ P] [Lattice P] [L.Law]
  [IsSite D] [IsSite E]

instance : (L.restrict F).Law where
  zero_fits := Law.zero_fits (L := L)
  add_fits := Law.add_fits (L := L)
  smul_fits := Law.smul_fits (L := L)
  fits_abs_le := Law.fits_abs_le (L := L)
  patch_bot :=
    (congrArg (·.restrict F) (Law.patch_bot (L := L))).trans (Display.Patch.restrict_top F)
  patch_anti _ _ h := Display.Patch.restrict_mono (Law.patch_anti (L := L) h) F
  ideal_add hp hq :=
    (congrArg (·.restrict F) (Law.ideal_add (L := L) hp hq)).trans
      (Frac.restrict_mul _ _ _)
  ideal_anti hp hq hpq := Frac.restrict_mono F (Law.ideal_anti (L := L) hp hq hpq)
  enlarge {s t} {p} h hp := by
    have H := congrArg (·.restrict F) (Law.enlarge (L := L) h hp)
    rw [Frac.restrict_mul, Frac.restrict_image] at H
    exact H
  ordinary s := (Frac.restrict_mono F (Law.ordinary (L := L) s)).trans_eq (Frac.restrict_one _)
  full {s} {p} {X} h hp := Frac.le_restrict_on F _ X
    (Law.full (L := L) (X := F.obj X) h hp)

/-- Pull along the restricting display map. -/
lemma comparable_restrict :
    L.Comparable (L.restrict F) F .id where
  mono := fun _ _ h => h
  transports s := by
    refine ⟨s, ⟨fun hp => hp, le_rfl, ?_⟩⟩
    intro p hp
    exact Law.enlarge (L := L.restrict F) le_rfl hp

end OAI.NumberTheory.Langlands.HeckeLFunctions.Orders
