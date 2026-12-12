module

public import OAI.NumberTheory.Transcendence.Geo.Ideal.HasGenerator
public import OAI.NumberTheory.Transcendence.Geo.Ideal.AffineSpace
public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.Gm

/-! # The affine line as affine space. Coordinate divisors.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace AlgebraicGeometry

universe u

open Scheme

namespace AffineSpace

variable {ι : Type u}

lemma hasGenerator_coordIdeal (S : Scheme.{u}) (i : ι) :
    (coordIdeal S i).HasGenerator (coord S i) :=
  fun x => by rw [stalk_coordIdeal, raw_apply]

lemma snc_coordIdeal (ι : Type u) [Finite ι] (S : Scheme.{u}) :
    (𝔸(ι; S) ↘ S).SNC (coordIdeal S) :=
  Hom.snc_iff.mpr fun x => .of_coord
    (fun _ => (fg_coordIdeal _ _).fgAt _) (chart x).coord
    Subtype.val_injective (fun _ => stalk_coordIdeal ..)

end AffineSpace

namespace A1

variable (R : Type u) [CommRing R]

set_option backward.isDefEq.respectTransparency false in
/-- A¹ as affine space. -/
def lineIso : (A1 R).X ≅ 𝔸(PUnit; Sp R) where
  hom := AffineSpace.homOfVector (A1 R).π (fun _ => coord R)
  inv := lift (𝔸(PUnit; Sp R) ↘ Sp R) (AffineSpace.coord (Sp R) ⟨⟩)
  hom_inv_id := hom_ext (by simp) (by simp)
  inv_hom_id := AffineSpace.hom_ext (by simp) (by simp)

@[reassoc]
lemma lineIso_hom_π :
    (lineIso R).hom ≫ 𝔸(PUnit; Sp R) ↘ Sp R = (A1 R).π :=
  AffineSpace.homOfVector_over ..

lemma lineIso_hom_appTop_coord (i : PUnit) :
    (lineIso R).hom.appTop (AffineSpace.coord _ i) = coord R :=
  AffineSpace.homOfVector_appTop_coord ..

/-- The origin as a divisor. -/
def originIdeal : (A1 R).X.IdealSheafData :=
  (AffineSpace.coordIdeal (Sp R) PUnit.unit).comap (lineIso R).hom

lemma hasGenerator_originIdeal : (originIdeal R).HasGenerator (coord R) := by
  rw [← lineIso_hom_appTop_coord R PUnit.unit]
  exact (AffineSpace.hasGenerator_coordIdeal _ _).comap _

lemma snc_originIdeal :
    (A1 R).π.SNC (fun _ : PUnit.{u+1} => originIdeal R) := by
  rw [← lineIso_hom_π]
  exact (AffineSpace.snc_coordIdeal _ _).precomp (lineIso R).hom

lemma range_complement_originIdeal :
    Set.range (Gm.toA1 R).hom = ((originIdeal R).support : Set (A1 R).X)ᶜ := by
  ext x
  change x ∈ (Gm.toA1 R).hom.opensRange ↔ x ∉ (originIdeal R).support
  rw [Gm.opensRange_toA1, (hasGenerator_originIdeal R).not_mem_support]

end A1

end AlgebraicGeometry
