module

public import OAI.NumberTheory.Langlands.ActionA.CoherentOn
public import OAI.NumberTheory.Langlands.ActionA.ModData
public import OAI.NumberTheory.Langlands.ActionA.Move
public import OAI.NumberTheory.Langlands.AF.Link

/-!
# Syntax for action laws

Equational checking for module actions. We use syntax of natural transformations
to transfer all required action laws uniformly, including naturality of the
associators. Words are lists in reverse order.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped Ac

structure Orch (C A : Ac.{0}) [Tensor A] where
  obj : A → AF C C
  map {a b} : Mor a b → AT (obj a) (obj b)
  assoc : ∀ a b, AI ((obj a).seq (obj b)) (obj (a ⊗ₒ b))
  unit : AI (obj (tUnit A)) (AF.id C)

namespace Orch

variable {C D A : Ac.{0}} [Tensor A] (S : Orch C A)

/-- Natural transformation terms. Basic arrows can be inserted after a
prefix, so the only whiskering constructor needed is `post`. -/
inductive Term : List A → List A → Type
  | map {a b} (f : Mor a b) (w : List A) : Term (a :: w) (b :: w)
  | assoc (a b) (w : List A) : Term (b :: a :: w) ((a ⊗ₒ b) :: w)
  | unit (w : List A) : Term ((tUnit A) :: w) w
  | id (w : List A) : Term w w
  | post {v w} (f : Term v w) (a) : Term (a :: v) (a :: w)
  | seq {u v w} (f : Term u v) (g : Term v w) : Term u w
  | add {v w} (f g : Term v w) : Term v w

/-- Equations required of the action data. -/
inductive Equation : {v w : List A} → Term v w → Term v w → Prop
  | id (a) : Equation (.map (aid a) []) (.id [a])
  | comp {a b c} (f : Mor a b) (g : Mor b c) :
      Equation (.map (f ≫ₐ g) []) (.seq (.map f []) (.map g []))
  | add {a b} (f g : Mor a b) :
      Equation (.map (f + g) []) (.add (.map f []) (.map g []))
  | natural {a a' b b'} (f : Mor a a') (g : Mor b b') : Equation
      (.seq (.post (.map f []) b) (.seq (.map g [a']) (.assoc _ _ [])))
      (.seq (.assoc a b []) (.map (f ⊗ₐ g) []))
  | pent (a b c) : Equation
      (.seq (.post (.assoc a b []) c)
        (.seq (.assoc _ _ []) (.map (tAssoc a b c).hom [])))
      (.seq (.assoc b c [a]) (.assoc _ _ []))
  | tri (a) : Equation
      (.seq (.assoc _ a []) (.map (tLUnit a).hom [])) (.post (.unit []) a)

def word : List A → AF C C
  | [] => AF.id C
  | a :: v => (word v).seq (S.obj a)

def read : {v w : List A} → Term v w → AT (S.word v) (S.word w)
  | _, _, .map f w => (S.map f).pre (S.word w)
  | _, _, .assoc a b w => (S.assoc a b).hom.pre (S.word w)
  | _, _, .unit w => S.unit.hom.pre (S.word w)
  | _, _, .id _ => .id _
  | _, _, .post f a => (read f).post (S.obj a)
  | _, _, .seq f g => (read f).seq (read g)
  | _, _, .add f g => read f + read g

def Laws (X : C) : Prop :=
  ∀ ⦃v w : List A⦄ ⦃t t' : Term v w⦄, Equation t t' →
    (S.read t).app X = (S.read t').app X

def Sound : Prop := ∀ X, S.Laws X

variable {S}

lemma Laws.iso {X Y} (h : S.Laws X) (e : IsoA X Y) : S.Laws Y := by
  intro v w t t' eh
  apply ((S.word v).iso e).hom_isIso.cancel_left.mp
  rw [AF.iso_hom, AT.natural, AT.natural, h eh]

namespace Laws

variable {X : C}

lemma id (h : S.Laws X) (a) : (S.map (aid a)).app X = aid _ :=
  h (.id a)

lemma comp (h : S.Laws X) {a b c} (f : Mor a b) (g : Mor b c) :
    (S.map (f ≫ₐ g)).app X = (S.map f).app X ≫ₐ (S.map g).app X :=
  h (.comp f g)

lemma add (h : S.Laws X) {a b} (f g : Mor a b) :
    (S.map (f + g)).app X = (S.map f).app X + (S.map g).app X :=
  h (.add f g)

lemma natural (h : S.Laws X) {a a' b b'} (f : Mor a a') (g : Mor b b') :
    (S.obj b).map ((S.map f).app X) ≫ₐ
        (S.map g).app ((S.obj a') X) ≫ₐ (S.assoc a' b').hom.app X =
      (S.assoc a b).hom.app X ≫ₐ (S.map (f ⊗ₐ g)).app X :=
  h (.natural f g)

end Laws

def action (S : Orch C A) (h : S.Sound) : ActionA C A where
  obj X a := (S.obj a) X
  map {_ _ a _} f u := (S.obj a).map f ≫ₐ (S.map u).app _
  map_aid X a := by rw [AF.map_aid, Mor.aid_seq, (h _).id]
  map_seq f g u v := by rw [AF.map_seq, (h _).comp, Mor.seq_assoc, AT.natural_seq, Mor.seq_assoc]
  add_map f g u := by rw [AF.map_add, Mor.add_seq]
  map_add f u v := by rw [(h _).add, Mor.seq_add]
  assoc X a b := (S.assoc a b).app X
  assoc_nat {_ _ a _ b _} f u v := by
    rw [AF.map_seq, Mor.seq_assoc, Mor.seq_assoc, ← AI.hom_app, (h _).natural]
    exact AT.natural_seq (S.assoc a b).hom f _
  unit X := S.unit.app X
  unit_nat f := by
    rw [(h _).id, Mor.seq_aid]
    exact S.unit.natural f

lemma action_aid (h : S.Sound) {X Y : C} (f : Mor X Y) (a) :
    (S.action h).map f (aid a) = (S.obj a).map f := by
  change _ ≫ₐ (S.map (aid a)).app Y = _
  rw [(h _).id, Mor.seq_aid]

lemma action_aid_left (h : S.Sound) (X : C) {a b} (f : Mor a b) :
    (S.action h).map (aid X) f = (S.map f).app X := by
  change (S.obj a).map (aid X) ≫ₐ _ = _
  rw [AF.map_aid, Mor.aid_seq]

lemma coherent (h : S.Sound) : (S.action h).Coherent where
  pentagon X a b c := by
    rw [action_aid, action_aid_left]
    exact h X (.pent a b c)
  triangle X a := by
    rw [action_aid_left, action_aid]
    exact h X (.tri a)

end Orch

namespace ActionA

variable {C A : Ac.{0}} [Tensor A] (S : ActionA C A)

def orch : Orch C A :=
  ⟨S.right, S.rightAT, S.assocAI, S.unitAI⟩

lemma sound {S : ActionA C A} (h : S.Coherent) : S.orch.Sound := by
  intro X v w t t' e
  cases e with
  | id a => exact S.map_aid X a
  | comp f g => exact (S.left X).map_seq f g
  | add f g => exact S.map_add _ f g
  | @natural a a' b b' f g =>
    change S.map (S.map (aid X) f) (aid b) ≫ₐ S.map (aid _) g ≫ₐ _ = _
    erw [← Mor.seq_assoc, ← S.map_seq, Mor.seq_aid, Mor.aid_seq]
    exact S.assoc_nat _ f g
  | pent a b c => exact h.pentagon X a b c
  | tri a => exact h.triangle X a

end ActionA

namespace Orch

variable {C D A : Ac.{0}} [Tensor A] (S : Orch C A) (T : Orch D A)

/-- A comparison respecting maps. -/
structure Shuttle (i : AF C D) where
  square (a) : i.Link i (S.obj a) (T.obj a)
  map {a b} (f : Mor a b) : (square a).Rel (square b) (S.map f) (T.map f)

/-- A comparison also respecting associativity and unit. -/
structure Bridge (i : AF C D) extends Shuttle S T i where
  assoc (a b) : ((square a).seq (square b)).Rel (square _) (S.assoc a b).hom (T.assoc a b).hom
  unit : (square _).Rel (.id _) S.unit.hom T.unit.hom

variable {S T} {i : AF C D}

namespace Bridge

variable (b : Bridge S T i)

def word : (v : List A) → i.Link i (S.word v) (T.word v)
  | [] => .id i
  | a :: v => (word v).seq (b.square a)

lemma rel : ∀ {v w : List A} (t : Term v w),
    (b.word v).Rel (b.word w) (S.read t) (T.read t)
  | _, _, .map f w => (b.map f).pre (b.word w)
  | _, _, .assoc a d w => by
      have h := (b.assoc a d).pre (b.word w)
      rw [← AF.Link.seq_assoc] at h
      exact h
  | _, _, .unit w => by
      have h := b.unit.pre (b.word w)
      rw [AF.Link.seq_id] at h
      exact h
  | _, _, .id _ => by intro X; simp [read]
  | _, _, .post t a => (rel t).post (b.square a)
  | _, _, .seq t u => (rel t).seq (rel u)
  | _, _, .add t u => by intro X; simp [read, Mor.add_seq, Mor.seq_add, rel t X, rel u X]

include b

lemma compat {X : C} {v w : List A} (t u : Term v w) :
    (T.read t).app (i X) = (T.read u).app (i X) ↔
      i.map ((S.read t).app X) = i.map ((S.read u).app X) := by
  rw [← ((b.word w).cmp.app X).hom_isIso.cancel_right, b.rel, b.rel]
  exact ((b.word v).cmp.app X).hom_isIso.cancel_left

lemma carry {X : C} (h : S.Laws X) : T.Laws (i X) := by
  intro v w t u e
  rw [b.compat (X := X), h e]

end Bridge

set_option backward.isDefEq.respectTransparency.types false in
def Shuttle.cross (b : Shuttle S T i) (h : S.Sound) (k : T.Sound) :
    (S.action h).Move (T.action k) i where
  app X a := (b.square a).cmp.app X
  natural := by
    intro X Y a d f g
    change ((T.obj a).map (i.map f) ≫ₐ (T.map g).app _) ≫ₐ _ =
      _ ≫ₐ i.map ((S.obj a).map f ≫ₐ (S.map g).app _)
    rw [Mor.seq_assoc, b.map, i.map_seq]
    exact (b.square a).cmp.natural_seq f _

def Bridge.modData (b : Bridge S T i) (h : S.Sound) (k : T.Sound) :
    (S.action h).ModData (T.action k) i where
  move := (b.cross h k).app
  natural := (b.cross h k).natural
  assoc X a c := by
    erw [action_aid, ← Mor.seq_assoc]
    exact (b.assoc a c X).symm
  unit X := ((b.unit X).symm).trans (Mor.seq_aid _)

end Orch
end OAI.NumberTheory.Langlands
