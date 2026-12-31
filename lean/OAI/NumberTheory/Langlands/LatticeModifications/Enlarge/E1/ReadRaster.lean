module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Spyglass
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Raster

/-!
# Extending screens

Grade-free part of E1. Given evaluation comparisons through a price
preserving enlargement j, again after batching, make Spyglass at
**any** station using that grid.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1

open Pair
open scoped Ac

set_option autoImplicit false

variable {C D : TriCat.{0}} {E F : Ac.{0}}
variable {j : AF C.ac D.ac} {ℓ : AF E F}

/-- Isomorphism of screens across j (category change) and ℓ (coefficients). -/
structure ReadScreen {s : Format} (j : AF C.ac D.ac) (ℓ : AF E F)
    (x : Screen s C E) (y : Screen s D F) where
  read (i) : AI ((x.view i).seq ℓ) (j.seq (y.view i))
  edge (X) k n :
    ((read _).app X).hom ≫ₐ (y.edge k n).app (j X) =
    ℓ.map ((x.edge k n).app X) ≫ₐ ((read _).app X).hom

namespace ReadScreen

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S] {b : Base S}
variable {s : Format} [Abel F] [Measured F]

abbrev spyglass (x : Station b s) {j : AF b.cat.ac D.ac} {ℓ : AF x.coeff F}
    {y : Screen s D F} (P : Price D) (r : ReadScreen j ℓ x.screen y) :
    Spyglass x j :=
  ⟨P, F, y, ℓ, r.read⟩

theorem good (x : Station b s) {j : AF b.cat.ac D.ac} {ℓ : AF x.coeff F}
    {y : Screen s D F} {P : Price D} (r : ReadScreen j ℓ x.screen y)
    (d : x.price.Display P j.untri) (l : ℓ.Scales 1) (p : y.Projects P) :
    (r.spyglass x P).Good :=
  ⟨d, l, p, fun a => r.edge (b.w a)⟩

end ReadScreen

variable {ι : Type} {d : ι → ℕ} {p : Panel d}

/-- Isomorphism of rasters across j and ℓ. -/
structure ReadRaster (j : AF C.ac D.ac) (ℓ : AF E F)
    (x : Raster p C E) (y : Raster p D F) where
  read (i) : AI ((x.view i).seq ℓ) (j.seq (y.view i))
  edge (X) t k i h :
    ((read _).app X).hom ≫ₐ (y.edge t k i h).app (j X) =
    ℓ.map ((x.edge t k i h).app X) ≫ₐ ((read _).app X).hom

section

variable {I J : Type} [Finite I] [Finite J]
variable {X : I → E} {Y : I → F} {X' : J → E} {Y' : J → F}

abbrev sum (a : ∀ i, IsoA (ℓ (X i)) (Y i)) : IsoA (ℓ (bipro X)) (bipro Y) :=
  (ℓ.biproIso X).trans (bipro.iso a)

theorem sum_matrix
    (a : ∀ i, IsoA (ℓ (X i)) (Y i)) (b : ∀ j, IsoA (ℓ (X' j)) (Y' j))
    (f : ∀ j i, Mor (X i) (X' j)) (g : ∀ j i, Mor (Y i) (Y' j))
    (h : ∀ j i, (a i).hom ≫ₐ g j i = ℓ.map (f j i) ≫ₐ (b j).hom) :
    (sum a).hom ≫ₐ bipro.matrix g =
    ℓ.map (bipro.matrix f) ≫ₐ (sum b).hom := by
  simp only [sum, IsoA.trans_hom, bipro.iso_hom]
  rw [Mor.seq_assoc, ← matrix_natural _ _ _ _ (fun j i => (h j i).symm)]
  rw [← Mor.seq_assoc, ← AF.biproIso_matrix, Mor.seq_assoc]

def distrib (ℓ : AF E F) (x : I → AF C.ac E) :
    AI ((sumAF x).seq ℓ) (sumAF fun i => (x i).seq ℓ) where
  app _ := ℓ.biproIso _
  natural _ := ℓ.biproIso_natural _

end

namespace ReadRaster

variable [Finite ι] {x : Raster p C E} {y : Raster p D F} (r : ReadRaster j ℓ x y)

/-- Batching. Evaluates to E1.sum of point readings on labels' entries. -/
@[implicit_reducible]
def screen (b : Budget) :
    ReadScreen j ℓ (x.screen b) (y.screen b) where
  read l := (distrib ℓ (x.list b l)).trans (sumAI fun _ => r.read _)
  edge X t k := sum_matrix _ _ _ _ (r.edge X t k)

end ReadRaster

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.E1
