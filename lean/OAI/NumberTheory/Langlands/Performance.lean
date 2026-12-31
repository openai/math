module

public import OAI.NumberTheory.Langlands.DG.OverAF
public import OAI.NumberTheory.Langlands.Orch
public import OAI.NumberTheory.Langlands.ActionA.RestrictCoherent

/-!
# Actions admitting enhancement (bit by bit)

On the homotopy category we have honest coherences (even pentagon etc.).
Each acting object comes with an enhancement of its action; each actor
arrow and associativity/unit promote to enhanced transformations, individually,
without requiring coherences between these promotions.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.DG
attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj
open _root_.CategoryTheory
open scoped Ac

variable {D : DGCat.{0}} [Stable D] {A : Ac.{0}} [Tensor A]

structure Perform (S : Orch D.triCat.ac A) where
  obj (a) : OverAF (S.obj a)
  arrow {a b} (f : Mor a b) : (obj a).promoted (obj b) (S.map f)
  assoc (a b) :
    ((obj a).seq (obj b)).promoted (obj _) (S.assoc a b).hom
  unit : (obj _).promoted (.id _) S.unit.hom

namespace Perform

variable {S : Orch D.triCat.ac A} (s : Perform S)

def word : (v : List A) → OverAF (S.word v)
  | [] => .id D
  | a :: w => (word w).seq (s.obj a)

lemma promote : ∀ {v w : List A} (t : Orch.Term v w),
    (s.word v).promoted (s.word w) (S.read t)
  | _, _, .map f w => (s.arrow f).pre (s.word w)
  | _, _, .assoc a b w => by
      have h := (s.assoc a b).pre (s.word w)
      rw [← OverAF.seq_assoc] at h
      exact h
  | _, _, .unit w => by
      have h := s.unit.pre (s.word w)
      rw [OverAF.seq_id] at h
      exact h
  | _, _, .id w => (s.word w).promoted_id
  | _, _, .post t a => (promote t).post (s.obj a)
  | _, _, .seq t u => (promote t).seq (promote u)
  | _, _, .add t u => (promote t).add (promote u)

lemma sound {J : Type*} (x : J → D.triCat.ac) (hx : ∀ j, S.Laws (x j))
    (detect : ∀ {v w : List A} {t u}, (s.word v).promoted (s.word w) t →
      (s.word v).promoted (s.word w) u →
      (∀ j, t.app (x j) = u.app (x j)) → t = u) :
    S.Sound := by
  intro X v w t u e
  rw [detect (s.promote t) (s.promote u) (fun j => hx j e)]

end Perform

/-- A performed action on a stable DG category. -/
structure Performance (D : DGCat.{0}) [Stable D] (A : Ac.{0}) [Tensor A] where
  data : Orch D.triCat.ac A
  perform : Perform data
  sound : data.Sound

namespace Performance

variable (s : Performance D A)

def action : ActionA D.triCat.ac A :=
  s.data.action s.sound

lemma coherent : s.action.Coherent :=
  Orch.coherent s.sound

/-- Enhanced endofunctor of an actor. -/
def actor (a : A) : Enh D D :=
  (s.perform.obj a).enh

lemma actor_map (a : A) {X Y : D.triCat.ac} (u : Mor X Y) :
    s.action.map u (aid a) = (acFunctor (s.actor a).h).map u :=
  (Orch.action_aid s.sound u a).trans ((s.perform.obj a).map_eq u).symm

end Performance

namespace Play

variable (S : Play D A)

/-- Basic endofunctor on AF. -/
abbrev af (a) := acFunctor (S.obj a).h

def step {a b} (u : Mor a b) : AT (S.af a) (S.af b) :=
  ⟨fun X => atV (S.map u) X, fun {X Y} f => @atV_nat _ _ _ _ (S.map u) X Y f⟩

def spin (a b) : AI ((S.af a).seq (S.af b)) (S.af (a ⊗ₒ b)) where
  app X := acIso (isoV (S.assoc a b) X)
  natural := by
    intro X Y f
    have e := @atV_nat _ _ _ _ (S.assoc a b).hom X Y f
    erw [DGCat.Obj.comp_h_map] at e
    exact e

def leave : AI (S.af (tUnit A)) (AF.id _) where
  app X := acIso (isoV S.unit X)
  natural := by
    intro X Y f
    have e := @atV_nat _ _ _ _ S.unit.hom X Y f
    erw [DGCat.eta_h_map] at e
    exact e

def orch : Orch D.triCat.ac A :=
  ⟨S.af, S.step, S.spin, S.leave⟩

lemma orch_action (h : S.orch.Sound) : S.orch.action h = S.action :=
  rfl

def perform : Perform S.orch where
  obj a := OverAF.basic (S.obj a)
  arrow f := OverAF.promoted_of (S.map f) (OverAF.basic_enh _) (OverAF.basic_enh _) (fun _ => .refl)
  assoc a b := OverAF.promoted_of (S.assoc a b).hom
    (by erw [OverAF.seq_enh, OverAF.basic_enh, OverAF.basic_enh])
    (OverAF.basic_enh _) (fun _ => .refl)
  unit := OverAF.promoted_of S.unit.hom (OverAF.basic_enh _) OverAF.id_enh (fun _ => .refl)

def performance (h : S.orch.Sound) : Performance D A :=
  ⟨S.orch, S.perform, h⟩

end Play
end OAI.NumberTheory.Langlands.DG

/-!
# Restriction of a performance

Again performed, with definitionally unchanged actors. The underlying
action agrees exactly with the usual restriction.
-/

namespace OAI.NumberTheory.Langlands.Orch
open scoped Ac

variable {C A B : Ac.{0}} [Tensor A] [Tensor B]

variable {S : Orch C B} (h : S.Sound) (i : TFun A B)

/-- Actor iso via the action. -/
def actIso {a b} (e : IsoA a b) : AI (S.obj a) (S.obj b) where
  app X := (S.action h).iso (.refl X) e
  natural f := by
    change _ ≫ₐ (S.action h).map (aid _) e.hom = (S.action h).map (aid _) e.hom ≫ₐ _
    rw [action_aid_left, action_aid_left]
    exact (S.map _).natural f

lemma actIso_hom {a b} (e : IsoA a b) : (actIso h e).hom = S.map e.hom :=
  AT.ext fun X => action_aid_left h X e.hom

def restrict : Orch C A where
  obj a := S.obj (i a)
  map f := S.map (i.map f)
  assoc a b := (S.assoc _ _).trans (actIso h (i.mul a b))
  unit := (actIso h i.unit.symm).trans S.unit

private def adjust (a : A) : (AF.id C).Link (AF.id C)
    (((S.action h).restrict i).orch.obj a) ((restrict h i).obj a) :=
  ⟨⟨fun X => .refl _, by
    intro X Y f
    change (S.obj (i a)).map f ≫ₐ aid _ =
      aid _ ≫ₐ (S.action h).map f (i.map (aid a))
    erw [i.map_aid, action_aid, Mor.aid_seq, Mor.seq_aid]⟩⟩

private def comparison :
    Bridge ((S.action h).restrict i).orch (restrict h i) (AF.id C) where
  square := adjust h i
  map f X := by
    change (S.map (i.map f)).app X ≫ₐ aid _ =
      aid _ ≫ₐ (S.action h).map (aid _) (i.map f)
    rw [Mor.seq_aid, Mor.aid_seq, action_aid_left]
  assoc a b X := by
    change _ ≫ₐ aid _ = ((S.obj (i b)).map (aid _) ≫ₐ aid _) ≫ₐ _
    erw [AF.map_aid,Mor.seq_aid,Mor.seq_aid,Mor.aid_seq]
    rfl
  unit X := by
    change _ ≫ₐ aid _ = aid _ ≫ₐ _
    erw [Mor.seq_aid,Mor.aid_seq]
    rfl

lemma sound_restrict : (restrict h i).Sound :=
  fun X => (comparison h i).carry (ActionA.sound ((coherent h).restrict i) X)

lemma action_restrict :
    (restrict h i).action (sound_restrict h i) = (S.action h).restrict i :=
  rfl

end OAI.NumberTheory.Langlands.Orch

namespace OAI.NumberTheory.Langlands.DG.Performance

open scoped Ac
variable {C : DGCat.{0}} [Stable C] {A B : Ac.{0}} [Tensor A] [Tensor B]
  (s : Performance C B) (i : TFun A B)

lemma promoted_iso {a b : B} (e : IsoA a b) :
    (s.perform.obj a).promoted (s.perform.obj b) (Orch.actIso s.sound e).hom := by
  rw [Orch.actIso_hom]
  exact s.perform.arrow _

def restrict : Performance C A where
  data := Orch.restrict s.sound i
  sound := Orch.sound_restrict s.sound i
  perform := {
    obj a := s.perform.obj (i a)
    arrow f := s.perform.arrow (i.map f)
    assoc a b := (s.perform.assoc _ _).seq (s.promoted_iso (i.mul a b))
    unit := (s.promoted_iso i.unit.symm).seq s.perform.unit
  }

lemma restrict_actor (a) : (s.restrict i).actor a = s.actor (i a) := rfl

lemma restrict_action : (s.restrict i).action = s.action.restrict i := rfl

end OAI.NumberTheory.Langlands.DG.Performance
