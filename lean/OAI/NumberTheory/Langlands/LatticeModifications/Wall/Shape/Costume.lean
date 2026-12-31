module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Ordinary
public import OAI.NumberTheory.Langlands.LatticeModifications.Residual
public import OAI.NumberTheory.Langlands.AG.Gr.Perfection
public import OAI.NumberTheory.Langlands.AG.Gr.Ac.GD
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LayoutGeo

/-!
# Deperfection of the raw action groupoid
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


namespace Shape

variable {R : Roster} (S : Shape R) (l : ℕ∞)

def patrolMap : GD.Map (S.gd l) (S.patrol l).gd (𝟙 _) where
  arr :=
    { app a := (a.fits.permit, a.src)
      naturality _ _ := rfl }
  src _ := rfl
  tgt _ := rfl
  comp _ _ _ := rfl

instance : IsIso (S.patrolMap l).arr := by
  rw [Space.isIso_iff_bijective]
  intro A
  exact Function.bijective_iff_has_inverse.mpr
    ⟨fun a => ⟨a.2,a.1.val,a.1.property⟩, fun _ => rfl, fun _ => rfl⟩


private theorem prod_perfect (X Y : Space R.k) [IsPerfect R.p X] [IsPerfect R.p Y] :
    IsPerfect R.p (X ×ₛ Y) :=
  ⟨fun A => (IsPerfect.bijective (X:=X) A).prodMap (IsPerfect.bijective (X:=Y) A)⟩

lemma script_patrol {A} (g : S.permit l A) (x : S.atlas l A) :
    (S.script l).app ((S.patrol l).act g x) =
      ((S.dance l).perfection R.p).act ((S.wax l).app g) ((S.script l).app x) := by
  have := prod_perfect (S.permit l) (S.atlas l)
  have h : (S.patrol l).mor ≫ S.script l =
      prod.map (S.wax l) (S.script l) ≫ ((S.dance l).perfection R.p).mor :=
    perfection.hom_ext _ (Space.hom_ext fun _ z => S.page_patrol l z.1 z.2)
  exact congrArg (·.app (g,x)) h

lemma isHom_wax : Gr.IsHom (S.wax l) := by
  let m := (Gr.Ac.regular (S.permit l)).mor
  let n := (Gr.Ac.regular ((S.castle l).perfection R.p)).mor
  have := prod_perfect (S.permit l) (S.permit l)
  have h : m ≫ S.wax l = prod.map (S.wax l) (S.wax l) ≫ n :=
    perfection.hom_ext _ (Space.hom_ext fun _ z => (S.isHom_stamp l).mul z.1 z.2)
  exact ⟨fun a b => congrArg (·.app (a,b)) h⟩

abbrev costume := ((S.dance l).perfection R.p).gd

def costumeMap : GD.Map (S.gd l) (S.costume l) (S.script l) :=
  (S.patrolMap l).trans ((S.patrol l).gdMap _ (S.isHom_wax l)
    (f := S.script l) (fun _ => S.script_patrol l))

instance (n : ℕ) : IsIso (S.costumeMap n).arr := by
  rw [Space.isIso_iff_bijective]
  intro A
  change Function.Bijective (Prod.map (S.wax n).app (S.script n).app ∘ (S.patrolMap n).arr.app (A:=A))
  exact Function.Bijective.comp
    (((Space.isIso_iff_bijective (S.wax n)).mp inferInstance A).prodMap
      ((Space.isIso_iff_bijective (S.script n)).mp inferInstance A))
    ((Space.isIso_iff_bijective (S.patrolMap n).arr).mp inferInstance A)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
