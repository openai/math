module

public import OAI.NumberTheory.Langlands.LatticeModifications.Torsion.Slit
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Studio

/-!
# Statement: period splits in a seed realization
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Studio

open DG Torsion _root_.CategoryTheory

variable {ι : Type} {U : Studio ι}

variable (U)

/-- Economic horizontal arrows forming a periodic exact sequence on each live reading. -/
def Drum {x : U.seed.Obj} (a b : U.seed.edge x x) : Prop :=
  ∀ p, U.roll.live x p →
    ExactA (U.roll.stroke a p) (U.roll.stroke b p) ∧
    ExactA (U.roll.stroke b p) (U.roll.stroke a p)

/-- Actual period images within the triangulated station (e.g. the seal itself),
and keeper arrows (in particular the arrows from ambient arrows which preserve
the image). This statement doesn't include authenticity such as pricing of rolls. -/
structure Waltzes {C : DGCat.{0}} [Stable C] (g : U.seed.Rep C.Obj) : Prop where
  slits : ∀ {x} (a b : U.seed.edge x x), U.Drum a b →
    Nonempty (Slit C.triCat (g.map a) (g.map b))
  functorial : ∀ {x x'} {a b : g.obj x ⟶ g.obj x} {a' b' : g.obj x' ⟶ g.obj x'}
    (u : Slit C.triCat a b) (v : Slit C.triCat a' b'), u.Functorial v

end Studio
end OAI.NumberTheory.Langlands.LatticeModifications
