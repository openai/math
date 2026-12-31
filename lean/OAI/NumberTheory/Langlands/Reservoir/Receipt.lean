module
public import OAI.NumberTheory.Langlands.LatticeModifications.Scan

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Reservoir

open CategoryTheory LatticeModifications DG

variable {G : Graph}
  {A C D T : Type*} [Category* A] [Category* C] [Category* D] [Category* T]

/-- Single-test response chart; obtained by evaluating a frame. -/
structure Receipt (y : G.Rep C) (R : Roll G T A)
    (J : A ⥤ D) (Γ : C ⥤ D) (p : T) where
  iso (i) (h : R.live i p) : Γ.obj (y.obj i) ≅ J.obj (R.obj i p)
  square {i j} (e : G.edge i j) (hi hj) :
    Γ.map (y.map e) ≫ (iso j hj).hom = (iso i hi).hom ≫ J.map (R.stroke e p)

/-- Sample any roll frame. -/
abbrev stamp {y : G.Rep C} {R : Roll G T A} {J : A ⥤ D} {V : C ⥤ T ⥤ D}
    (f : (R.post J).Frame (y.post V)) (p) :
    Receipt y R J (V ⋙ (evaluation T D).obj p) p where
  iso i := (f.vertex i).iso p
  square e := f.naturality e p

end OAI.NumberTheory.Langlands.Reservoir
