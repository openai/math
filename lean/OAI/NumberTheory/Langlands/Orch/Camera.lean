module

public import OAI.NumberTheory.Langlands.PerformanceInsert
public import OAI.NumberTheory.Langlands.Orch
public import Mathlib.Order.Filter.Basic

/-!
# Acting through an observing camera

Constructor target for detector-side action calculations. First a
single-observation calculus, then a family of observations.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.Orch.Bridge

open scoped Ac
open Active

variable {A D C : Ac.{0}} [Tensor A] {F : AF A C}
  {S : Orch D A} {T : Orch C A} {o : AF D C} (b : S.Bridge T o)

/-- Bring an observation through action. -/
def go (a x) : IsoA (o (S.obj a x)) (T.obj a (o x)) :=
  ((b.square a).cmp.app x).symm

lemma go_obj {x y} (f : Mor x y) (a) :
    o.map ((S.obj a).map f) ≫ₐ (b.go a _).hom =
      (b.go a _).hom ≫ₐ (T.obj a).map (o.map f) := by
  exact ((b.square a).cmp.inv.natural f)

lemma go_map (x : D) {a a'} (f : Mor a a') :
    o.map ((S.map f).app x) ≫ₐ (b.go a' _).hom =
      (b.go a _).hom ≫ₐ (T.map f).app (o x) := by
  have c := b.map f x
  change _ ≫ₐ (b.go a' _).inv = (b.go a _).inv ≫ₐ _ at c
  apply (b.go a x).inv_isIso.cancel_left.mp
  rw [← Mor.seq_assoc,← c,Mor.seq_assoc,IsoA.inv_hom,Mor.seq_aid,raₐ% IsoA.inv_hom]

lemma go_unit (x : D) :
    o.map (S.unit.app x).hom = (b.go _ _).hom ≫ₐ (T.unit.app (o x)).hom := by
  apply (b.go _ _).inv_isIso.cancel_left.mp
  rw [raₐ% IsoA.inv_hom]
  exact (b.unit x).symm.trans (Mor.seq_aid _)

lemma go_assoc (x : D) (a c) :
    o.map ((S.assoc a c).app x).hom ≫ₐ (b.go _ _).hom =
      (b.go c _).hom ≫ₐ (T.obj c).map (b.go a x).hom ≫ₐ ((T.assoc a c).app (o x)).hom := by
  have e : ((T.assoc a c).app (o x)).hom ≫ₐ (b.go _ _).inv =
      ((T.obj c).map (b.go a _).inv ≫ₐ (b.go c _).inv) ≫ₐ o.map ((S.assoc a c).app x).hom :=
    b.assoc a c x
  apply (b.go _ _).inv_isIso.cancel_right.mp
  rw [Mor.seq_assoc,Mor.seq_assoc,Mor.seq_assoc,IsoA.hom_inv,Mor.seq_aid,e,
      Mor.seq_assoc,← raₐ% AF.map_seq,IsoA.hom_inv,AF.map_aid,Mor.aid_seq,raₐ% IsoA.hom_inv]

variable {s : T.Sound} (z : (ActionA.regular A).ModData (T.action s) F)
  {X Y : A} {x y : D}

/-- New ambient row after acting. -/
def grow (i : Mor (o x) (F X)) (a) :
    Mor (o (S.obj a x)) (F (X ⊗ₒ a)) :=
  (b.go a x).hom ≫ₐ z.aug i a

def plus {u : C} (i : Mor u (F X)) (a) :
    Mor (T.obj a u) (F (X ⊗ₒ a)) :=
  z.aug i a

lemma grow_eq (i : Mor (o x) (F X)) (a) :
    b.grow z i a = (b.go a _).hom ≫ₐ plus z i a := rfl

lemma grow_obj {i : Mor (o x) (F X)} {j : Mor (o y) (F Y)}
    {f : Mor x y} {g} (h : o.map f ≫ₐ j = i ≫ₐ g) (a) :
    o.map ((S.obj a).map f) ≫ₐ b.grow z j a =
      b.grow z i a ≫ₐ z.active.wr g a := by
  have k := z.aug_map h a
  rw [action_aid] at k
  have k' : (T.obj a).map (o.map f) ≫ₐ plus z j a = plus z i a ≫ₐ _ := k
  rw [grow_eq,grow_eq,raₐ% go_obj,k',Mor.seq_assoc]

lemma grow_cross (i : Mor (o x) (F X)) {a c} (f : Mor a c) :
    o.map ((S.map f).app x) ≫ₐ b.grow z i c = b.grow z i a ≫ₐ z.active.wl _ (F.map f) := by
  rw [grow_eq,grow_eq,raₐ% go_map,Mor.seq_assoc]
  congr 1
  have k := z.aug_cross i f
  rw [action_aid_left] at k
  exact k

lemma grow_unit (i : Mor (o x) (F X)) :
    o.map (S.unit.app x).hom ≫ₐ i = b.grow z i _ ≫ₐ F.map (tRUnit _).hom := by
  rw [grow_eq,go_unit,Mor.seq_assoc,Mor.seq_assoc]
  congr 1
  exact (z.aug_unit i).symm

lemma plus_pre {u v : C} (i : Mor v (F X)) (f : Mor u v) (a) :
    plus z (f ≫ₐ i) a = (T.obj a).map f ≫ₐ plus z i a := by
  have eq (w : C) (j : Mor w (F X)) :
      plus z j a = (T.obj a).map j ≫ₐ (z.zip _ _).hom := by
    rw [plus,ActionA.ModData.aug,action_aid]
    rfl
  erw [eq,eq,AF.map_seq,Mor.seq_assoc]

lemma grow_assoc (i : Mor (o x) (F X)) (a c) :
    o.map ((S.assoc a c).app x).hom ≫ₐ b.grow z i _ =
      b.grow z (b.grow z i a) c ≫ₐ F.map (tAssoc _ _ _).hom := by
  rw [grow_eq,grow_eq,grow_eq,plus_pre,raₐ% go_assoc,
    Mor.seq_assoc _ (_ ≫ₐ plus _ _ c),Mor.seq_assoc _ (plus _ _ c)]
  congr 2
  exact (z.aug_assoc i a c).symm

end OAI.NumberTheory.Langlands.Orch.Bridge

namespace OAI.NumberTheory.Langlands.Orch

open scoped Ac
open Filter Active

variable {A D C : Ac.{0}} [Tensor A] {F : AF A C}
  {S : Orch D A} {T : Orch C A}
  {s : T.Sound} (z : (ActionA.regular A).ModData (T.action s) F) {M : Type}

structure Camera (S : Orch D A) (T : Orch C A) (M : Type) where
  high : Filter M
  ok : M → D → Prop
  obs : M → AF D C
  bridge (m) : S.Bridge T (obs m)
  test : M → M → Type
  ray {m n} : test m n → AT (obs m) (obs n)

namespace Camera
variable (c : Camera S T M)

def Lit (x : D) : Prop :=
  ∀ᶠ m in c.high, c.ok m x

structure Clear : Prop where
  ray_act {m n} (t : c.test m n) (a x) :
    (c.ray t).app (S.obj a x) ≫ₐ ((c.bridge n).go a x).hom =
      ((c.bridge m).go a x).hom ≫ₐ (T.obj a).map ((c.ray t).app x)
  ok_actor (m a x) : c.ok m x → c.ok m (S.obj a x)
  sharp {x y} (f g : Mor x y) (hx : c.Lit x) (hy : c.Lit y) :
    (∀ᶠ m in c.high, (c.obs m).map f = (c.obs m).map g) → f = g
  lift {x y : D} (live : M → Prop) (hl : ∀ᶠ m in c.high, live m)
      (hx : ∀ m, live m → c.ok m x) (hy : ∀ m, live m → c.ok m y)
      (u : ∀ m, live m → IsoA (c.obs m x) (c.obs m y))
      (natural : ∀ {m n} (t : c.test m n) (p : live m) (q : live n),
        (c.ray t).app x ≫ₐ (u n q).hom = (u m p).hom ≫ₐ (c.ray t).app y) :
    ∃ v : IsoA x y, ∀ m p, (c.obs m).map v.hom = (u m p).hom

namespace Clear

variable {c} (e : c.Clear)
include e

lemma lit {x} (h : c.Lit x) (a) : c.Lit (S.obj a x) :=
  h.mono (fun m => e.ok_actor m a x)

lemma word {x} (h : c.Lit x) (v) : c.Lit (S.word v x) := by
  induction v with
  | nil => exact h
  | cons a v ih => exact e.lit ih a

lemma laws (k : T.Sound) {x} (h : c.Lit x) : S.Laws x := by
  intro v w t u g
  exact e.sharp _ _ (e.word h v) (e.word h w) (Eventually.of_forall fun m =>
    ((c.bridge m).compat t u).mp (k _ g))

lemma grow_ray {m n} (t : c.test m n) {x : D} {X Y : A}
    {i : Mor (c.obs m x) (F X)} {j : Mor (c.obs n x) (F Y)} {g}
    (h : (c.ray t).app x ≫ₐ j = i ≫ₐ g) (a) :
    (c.ray t).app (S.obj a x) ≫ₐ (c.bridge n).grow z j a =
      (c.bridge m).grow z i a ≫ₐ z.active.wr g a := by
  rw [Bridge.grow_eq,Bridge.grow_eq,raₐ% e.ray_act,Mor.seq_assoc]
  congr 1
  have k := z.aug_map h a
  rw [action_aid] at k
  exact k

end Clear
end Camera
end OAI.NumberTheory.Langlands.Orch
