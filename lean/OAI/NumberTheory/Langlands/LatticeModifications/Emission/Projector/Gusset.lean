module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Screen
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Triangle
public import OAI.NumberTheory.Langlands.LatticeModifications.Part

/-! # Remembering seed isos in emission and triangular composition -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector
open _root_.CategoryTheory PIT DG

set_option backward.isDefEq.lazyProjDelta false

variable [Serre.Available.{0}]
    {K : Ac.{0}} [Tensor K] {I J J' : Type}
    {x : Lot K I} {y : Lot K J} {z : Lot K J'}
    {D : Type} [AddCommGroup D] {e : D → Prop}
    {ι : Type} {L : Lab ι} {m : Seal.Mode}
    {b : x.U.Branch y.U} {c : y.U.Branch z.U}

/-- Seed isos chosen for an already emitted map. -/
structure Gusset (P : Projector x y b)
    (m : Seal.Mode) (A : Screen x e L) (B : Screen y e L)
    (F : (A.sec m).C ⟶ (B.sec m).C) where
  admits : P.Admits
  carry : (admits.signal e).Carry ((A.key m).post F.h) (B.key m)

variable {A : Screen x e L} {B : Screen y e L} {C : Screen z e L}
    {P : Projector x y b} {Q : Projector y z c} {R : Projector x z (b.trans c)}
    {F : (A.sec m).C ⟶ (B.sec m).C}
    {G : (B.sec m).C ⟶ (C.sec m).C} {H : (A.sec m).C ⟶ (C.sec m).C}

def Emits.gusset {r} (h : P.Emits m A B r F) : P.Gusset m A B F :=
  ⟨h.admits,h.carries.some⟩

namespace Gusset

variable (p : P.Gusset m A B F)

abbrev v := (p.admits.signal e).v

def chi (i) : F.h.obj ((A.key m).obj i) ≅ (B.key m).obj (p.v i) :=
  p.carry.iso i

/-- Send an out-arrow from a core seed. -/
def shoot {i Z} (t : (A.key m).obj i ⟶ Z) :
    (B.key m).obj (p.v i) ⟶ F.h.obj Z :=
  (p.chi i).inv ≫ F.h.map t


variable (q : Q.Gusset m B C G) (r : R.Gusset m A C H)

/-- Iso compatibility. Target vertex computes definitionally. -/
def Triangle (l : F.h ⋙ G.h ≅ H.h) : Prop :=
  ∀ i, G.h.map (p.chi i).hom ≫ (q.chi (p.v i)).hom =
    l.hom.app ((A.key m).obj i) ≫ (r.chi i).hom

omit [Serre.Available] in
private theorem shoot_basic
    {X Y Z : Type} [Category X] [Category Y] [Category Z]
    {A : X ⥤ Y} {B : Y ⥤ Z} {C : X ⥤ Z}
    {x : X} {y : Y} {z : Z}
    (p : A.obj x ≅ y) (q : B.obj y ≅ z) (r : C.obj x ≅ z)
    (l : A ⋙ B ≅ C)
    (a : B.map p.hom ≫ q.hom = l.hom.app x ≫ r.hom)
    {x'} (t : x ⟶ x') :
    (q.inv ≫ B.map (p.inv ≫ A.map t)) ≫ l.hom.app x' =
      r.inv ≫ C.map t := by
  apply (cancel_epi (B.map p.hom ≫ q.hom)).mp
  conv_rhs => rw [a]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc]
  exact l.hom.naturality t

variable {p q r} in
theorem Triangle.shoot {l}
    (a : p.Triangle q r l)
    {i Z} (t : (A.key m).obj i ⟶ Z) :
    q.shoot (p.shoot t) ≫ l.hom.app Z = r.shoot t := by
  exact shoot_basic (p.chi i) (q.chi (p.v i)) (r.chi i) l (a i) t

/-- Strong form of triangularity. -/
theorem triangle [SealLaw] {rF rG rH}
    (chain : P.scope.Chains Q.scope R.scope)
    (share : Q.Shares)
    (h : A.scene.Ready) (d : A.scene.Dense m (x.take e))
    (cp : ∀ ⦃w⦄, w ∈ L.tube → m.Complete ((C.sec m).P.price w))
    (hF : A.scene.Runs m (B.sec m).P.price rF F)
    (hG : B.scene.Runs m (C.sec m).P.price rG G)
    (hH : A.scene.Runs m (C.sec m).P.price rH H) :
    ∃ l, p.Triangle q r l := by
  let k := Signal.Carry.triangle chain share (p.carry.post G.h) q.carry r.carry
  have fg : A.scene.Runs m (C.sec m).P.price (rF*rG) (F ≫ G) :=
    fun _ hw => (hF hw).trans (hG hw)
  obtain ⟨l,a⟩ := Across.post
    (d.iso_small h cp fg hH) (DMap.hComp F G) (Iso.refl _) k
  refine ⟨l,fun i => ?_⟩
  erw [a i]
  change _ = ((_ ≫ _) ≫ (r.chi i).inv) ≫ _
  erw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rfl

end Gusset
end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector
