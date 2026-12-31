module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Ordinary
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reframe
import OAI.NumberTheory.Langlands.SpacePullback

/-!
# Varying ordinary actors

`court`: family of reframing groups with varying inputs. Any Reframe arrow
space is obtained from its perfection by base change.
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape

variable {R : Roster} (S : Shape R) (l : ℕ∞)

/-- Ordinary input parameters. -/
def inputsOrd : Space R.k where
  obj A := S.Panel → A
  map f q i := f (q i)
  map_id _ := rfl
  map_comp _ _ _ := rfl

@[ext]
structure Dancer (A : R.Alg) where
  q : S.Panel → A
  actor : S.Changes (JetRing R.p l A)
  fit : actor ∈ S.fitsOrd l q

variable {A B : R.Alg}

abbrev Dancer.pack {S : Shape R} {l : ℕ∞} (g : S.Dancer l A) : S.fitsOrd l g.q :=
  ⟨g.actor,g.fit⟩

def court : Space R.k where
  obj := S.Dancer l
  map f g :=
    ⟨S.inputsOrd.map f g.q, _,
      (S.castMap l (q' := S.inputsOrd.map f g.q) f (fun _ => rfl) g.pack).property⟩
  map_id g := Dancer.ext rfl (congrArg Subtype.val (S.castMap_id l g.pack))
  map_comp f g a := Dancer.ext rfl (congrArg Subtype.val (S.castMap_comp l f g
    (q' := S.inputsOrd.map f a.q) (q'' := S.inputsOrd.map _ (S.inputsOrd.map _ a.q))
    (fun _ => rfl) (fun _ => rfl) a.pack))

def courtBase : S.court l ⟶ S.inputsOrd where
  app := Dancer.q
  naturality _ _ := rfl

def courtDance : S.court l ×ₛ S.table l ⟶ S.table l where
  app x := S.castAct l x.1.pack x.2
  naturality f x := (S.castAct_natural l (q' := S.inputsOrd.map f x.1.q)
    f (fun _ => rfl) x.1.pack x.2).symm

def courtUnit : S.inputsOrd ⟶ S.court l where
  app q := ⟨q, 1, Subgroup.one_mem _⟩
  naturality f _ := Dancer.ext rfl (map_one (Changes.map (S := S) (JetRing.map (p:=R.p) (l:=l) f.hom.toRingHom))).symm

def courtZero : pt R.k ⟶ S.inputsOrd where
  app _ := fun _ => 0
  naturality f _ := funext fun _ => (map_zero f.hom).symm

def castleIncl : S.castle l ⟶ S.court l where
  app g := ⟨0,g.val,g.property⟩
  naturality f g := by
    refine Dancer.ext (funext fun _ => (map_zero f.hom).symm) ?_
    exact Eq.refl (Changes.map (JetRing.map f.hom.toRingHom) g.val)

lemma castleIncl_isPullback :
    IsPullback (S.castleIncl l) (toPt _) (S.courtBase l) S.courtZero := by
  refine Space.isPullback_of_app rfl ?_ ?_
  · intro _ _ _ h _
    exact Subtype.ext (congrArg Dancer.actor h)
  · rintro _ ⟨q,a,h⟩ _ (e : q = 0)
    subst q
    exact ⟨⟨a,h⟩,rfl,rfl⟩

@[reassoc (attr := simp)] lemma courtUnit_base :
    S.courtUnit l ≫ S.courtBase l = 𝟙 _ := rfl

@[reassoc] lemma castleIncl_courtDance :
    prod.map (S.castleIncl l) (𝟙 _) ≫ S.courtDance l = (S.dance l).mor := rfl

def festival := (S.court l).onCore R.p

def theme : S.festival l ⟶ S.inputs :=
  (S.courtBase l).onCore R.p

def gala : S.festival l ⟶ S.court l :=
  (S.court l).coreProj R.p

end Shape

namespace Reframe

open Shape

variable {R : Roster} {S : Shape R} {X : Space R.k} (l : ℕ∞) (p : X ⟶ S.inputs)

def mask : arrows l p ⟶ S.festival l where
  app a := ⟨p.app a.src, a.actor, a.fits⟩
  naturality f a := Dancer.ext (p.naturality ..) (Eq.refl (Changes.map (R.jetMap l f) a.actor))

lemma mask_isPullback : IsPullback (mask l p) (src l p) (S.theme l) p := by
  refine Space.isPullback_of_app rfl ?_ ?_
  · intro _ _ _ h e
    exact Arrow.ext e (congrArg Dancer.actor h)
  · rintro _ ⟨q,a,h⟩ x (e : q = p.app x)
    subst q
    exact ⟨⟨x,a,h⟩,rfl,rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reframe
