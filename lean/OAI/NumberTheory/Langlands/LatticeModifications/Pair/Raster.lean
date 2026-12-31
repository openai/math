module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Panel
public import OAI.NumberTheory.Langlands.AbelBipro

/-!
# Single-point inputs to a panel screen

The screen at a label is the biproduct over the entries of the
label; the differential at a test comes from specified arrows between
the points of successive layers.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

section

variable {I J : Type*} [Finite I] [Finite J]
variable {C : Ac} {D : Ac}

abbrev sumAF (F : I → AF C D) : AF C D where
  obj X := bipro (fun i => F i X)
  map f := bipro.map (fun i => (F i).map f)
  map_aid _ := by simp
  map_seq _ _ := by simp [bipro.map_seq_map]
  map_add _ _ := by simp [bipro.map_add]

lemma matrix_natural {X X' : I → C} {Y Y' : J → C}
    (a : ∀ i, Mor (X i) (X' i)) (b : ∀ j, Mor (Y j) (Y' j))
    (f : ∀ j i, Mor (X i) (Y j)) (g : ∀ j i, Mor (X' i) (Y' j))
    (comm : ∀ j i, f j i ≫ₐ b j = a i ≫ₐ g j i) :
    bipro.matrix f ≫ₐ bipro.map b = bipro.map a ≫ₐ bipro.matrix g :=
  bipro.ext fun j i => by
    simp [bipro.entry, bipro.matrix, comm]

abbrev matrixAT {F : I → AF C D} {G : J → AF C D}
    (e : ∀ j i, AT (F i) (G j)) : AT (sumAF F) (sumAF G) where
  app X := bipro.matrix (fun j i => (e j i).app X)

  natural f := (matrix_natural _ _ _ _ (fun j i => ((e j i).natural f).symm)).symm

abbrev sumAI {F G : I → AF C D} (e : ∀ i, AI (F i) (G i)) : AI (sumAF F) (sumAF G) where
  app X := bipro.iso fun i => (e i).app X
  natural _ := by simp [sumAF, bipro.map_seq_map, AI.natural]

end

variable {ι : Type} {d : ι → ℕ}

namespace Panel.Test
variable {p : Panel d} (t : p.Test)

abbrev Layer (k : ℕ) := ↥({s | t.wt s = k} : Set t.Cube)

abbrev pt {k} (s : t.Layer k) := t.point s.val

end Panel.Test

structure Raster (p : Panel d) (C : TriCat.{0}) (E : Ac.{0}) where
  view : p.Point → AF C.ac E
  edge (t : p.Test) (k : ℕ) (j : t.Layer (k+1)) (i : t.Layer k) :
    AT (view (t.pt i)) (view (t.pt j))

namespace Raster

variable {p : Panel d} {C D : TriCat.{0}} {E : Ac.{0}}

variable (r : Raster p C E) (s : Raster p D E)

/-- Positivity, tested on individual points. -/
def Pos (X : C.ac) : Prop :=
  ∀ i, Above (r.view i) 0 (C.unpack X) ∧ Below (r.view i) 0 (C.unpack X)

abbrev list (b : Budget) (l : p.Label) := fun i => r.view (Panel.entry b l i)

variable [Finite ι]


def screen (b : Budget) : Screen (p.format b) C E where
  view l := sumAF (r.list b l)
  edge t k := matrixAT (r.edge t k)

end Raster
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
