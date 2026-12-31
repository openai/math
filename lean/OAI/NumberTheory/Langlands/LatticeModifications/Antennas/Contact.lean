module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal

/-! # A contact is a list of matched fees at positions

The request that contact be made asks for a comparison isomorphism
natural in ticks (peer), between observations along the two years. At each
matched position the specified iso must be the one coming from this
peer and a single anchor iso. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG CategoryTheory

open Emission

variable {G H : Graph} {T C : Type} [SmallCategory T] [SmallCategory C]

/-- For two rolls in a common comparison category. -/
structure Contact (R : Roll G T C) (S : Roll H T C) where
  Pt : Type
  left : Pt → G.Obj
  right : Pt → H.Obj
  iso (p : Pt) (t : T) : R.live (left p) t → S.live (right p) t →
    (R.obj (left p) t ≅ S.obj (right p) t)

namespace Contact

variable {R : Roll G T C} {S : Roll H T C}
variable {A B D : Type} [SmallCategory A] [SmallCategory B] [SmallCategory D]
variable {X : G.Rep A} {Y : H.Rep B}

def post (c : Contact R S) (i : C ⥤ D) : Contact (R.post i) (S.post i) where
  Pt := c.Pt
  left := c.left
  right := c.right
  iso p t h k := i.mapIso (c.iso p t h k)

/-- Contact is achieved by some calibration on the given live frames. -/
def Heard (c : Contact R S) (α : A ⥤ B)
    {x : A ⥤ T ⥤ C} {y : B ⥤ T ⥤ C}
    (a : R.Frame (X.post x)) (b : S.Frame (Y.post y)) : Prop :=
  ∃ peer : x ≅ α ⋙ y,
    ∀ p, ∃ r : α.obj (X.obj (c.left p)) ≅ Y.obj (c.right p),
      ∀ t h k,
        (peer.hom.app (X.obj (c.left p))).app t ≫ (y.map r.hom).app t ≫
            ((b.vertex _).iso t k).hom =
        ((a.vertex _).iso t h).hom ≫ (c.iso p t h k).hom

variable {G' H' : Graph}

def yoke (u : G'.Map G) (v : H'.Map H)
    {s : Signal G' H'} (z : s.Yoke (R.pre u) (S.pre v)) :
    Contact R S where
  Pt := G'.Obj
  left := u.obj
  right p := v.obj (s.v p)
  iso := z.iso

def direct (v : G.Map H) (S : Roll H T C) : Contact (S.pre v) S where
  Pt := G.Obj
  left := id
  right := v.obj
  iso _ _ _ _ := Iso.refl _

end Contact

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
