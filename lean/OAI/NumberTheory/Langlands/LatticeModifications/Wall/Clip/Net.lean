module

public import OAI.NumberTheory.Langlands.AG.QIdealDescent
public import OAI.NumberTheory.Langlands.AG.FpqcDesc
public import OAI.NumberTheory.Langlands.AG.SchemeFpqc
import OAI.NumberTheory.Langlands.AG.QIdealFlat

/-!
# Descent along a net of tests

A predicate on ring-points has good descent when locally every point
specializes from a good point, and such specializations are locally
connected. We'll use this with perfect points where the wall parameter
remains regular, and suitable fees have trivializations. This lets one
construct quasi coherent ideals on the total wall and exceptional
quotients on a special support, with a little more flexibility than
simply specifying data on a fixed atlas.

We give a "thickness" criterion: the good points in the first condition
can be chosen so as to even admit local common refinements with any other
good point specializing to the same point.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip

open AG Space _root_.CategoryTheory

variable {k : Type} [CommRing k] {X Y Z : Space k}

structure Net (X : Space k) where
  good : ∀ {A}, X A → Prop

namespace Net

variable {N : Net X} {A B : CommAlgCat.{0} k} {x : X A}

structure Earlier (N : Net X) (x : X A) where
  ring : CommAlgCat.{0} k
  point : X ring
  good : N.good point
  into : ring ⟶ A
  eqn : X.map into point = x

def itself (N : Net X) (h : N.good x) : N.Earlier x :=
  ⟨A,x,h,𝟙 _, X.map_id _⟩

def Earlier.send (a : N.Earlier x) (φ : A ⟶ B) {y : X B}
    (h : X.map φ x = y) : N.Earlier y :=
  ⟨a.ring,a.point,a.good,a.into ≫ φ, by rw [X.map_comp, a.eqn, h]⟩

def Hop (a b : N.Earlier x) : Prop :=
  ∃ ψ : a.ring ⟶ b.ring, X.map ψ a.point = b.point ∧ ψ ≫ b.into = a.into

def Leading (a : N.Earlier x) : Prop :=
  ∀ b : N.Earlier x, FLocal A fun φ =>
    ∀ ⦃y⦄ (h : X.map φ x = y), ∃ c : N.Earlier y,
      Hop (a.send φ h) c ∧ Hop (b.send φ h) c

def Covers (N : Net X) : Prop :=
  ∀ ⦃A⦄ (x : X A), FLocal A fun φ => Nonempty (N.Earlier (X.map φ x))

def Thick (N : Net X) : Prop :=
  ∀ ⦃A⦄ (x : X A), FLocal A fun φ => ∃ a : N.Earlier (X.map φ x), Leading a

lemma Thick.covers (t : N.Thick) : N.Covers :=
  fun _ x => (t x).mono fun _ ⟨a,_⟩ => ⟨a⟩

lemma Covers.on (h : N.Covers) (f : Y ⟶ X) (y : Y A) :
    FLocal A fun φ => Nonempty (N.Earlier (f.app (Y.map φ y))) :=
  (h (f.app y)).mono fun _ h => by rw [f.naturality]; exact h

def Linked (a b : N.Earlier x) := Relation.EqvGen Hop a b

lemma Linked.eq {α : Sort*} (r : N.Earlier x → α) (h : ∀ a b, Hop a b → r a = r b)
    {a b} (w : Linked a b) : r a = r b := by
  induction w with
  | rel _ _ e => exact h _ _ e
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i j => exact i.trans j

lemma Thick.links (t : N.Thick) (a b : N.Earlier x) :
    FLocal A fun φ => ∀ ⦃y⦄ (h : X.map φ x = y), Linked (a.send φ h) (b.send φ h) := by
  apply (t x).bind
  rintro _ φ ⟨c,l⟩
  apply ((l (a.send φ rfl)).and (l (b.send φ rfl))).mono
  rintro _ ψ ⟨u,v⟩ _ h
  have h' := (X.map_comp ..).symm.trans h
  obtain ⟨_,i,j⟩ := u h'
  obtain ⟨_,s,t⟩ := v h'
  unfold Linked
  exact .trans _ _ _
    (.trans _ _ _ (.rel _ _ j) (.symm _ _ (.rel _ _ i)))
    (.trans _ _ _ (.rel _ _ s) (.symm _ _ (.rel _ _ t)))

def Earlier.on {f : Y ⟶ X} {y : Y A} (a : N.Earlier (f.app y)) (φ : A ⟶ B)
    {z : Y B} (h : Y.map φ y = z) : N.Earlier (f.app z) :=
  a.send φ ((f.naturality ..).symm.trans (congrArg _ h))

lemma Thick.desc [FpqcSheaf Z] (t : N.Thick) (f : Y ⟶ X)
    (v : ∀ {A} (y : Y A), N.Earlier (f.app y) → Z A)
    (nat : ∀ {A B} (φ : A ⟶ B) (y : Y A) (a),
      Z.map φ (v y a) = v _ (a.on φ rfl))
    (step : ∀ {A} (y : Y A) (a b), Hop a b → v y a = v y b) :
    ∃ g : Y ⟶ Z, ∀ ⦃A⦄ (y : Y A) (a), g.app y = v y a := by
  obtain ⟨g,h⟩ := FpqcSheaf.exists_hom (fun y z => ∃ a, z = v y a)
    (by
      rintro _ _ φ y _ ⟨a,rfl⟩
      exact ⟨_, nat φ y a⟩)
    (by
      rintro _ y _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      apply FpqcSheaf.eq
      apply (t.links a b).mono
      intro _ φ e
      rw [nat, nat]
      exact Linked.eq _ (step _) (e _))
    (fun y => (t.covers.on f y).mono fun _ ⟨a⟩ => ⟨_,a,rfl⟩)
  exact ⟨g, fun _ _ a => h _ _ ⟨a,rfl⟩⟩

lemma Thick.desc_hom (t : N.Thick) (f : Y ⟶ X) {M P : QC Y}
    (v : ∀ {A} (y : Y A), N.Earlier (f.app y) → M.obj y →ₗ[A] P.obj y)
    (nat : ∀ {A B} (φ : A ⟶ B) (y : Y A) (a m),
      P.map φ rfl (v y a m) = v _ (a.on φ rfl) (M.map φ rfl m))
    (step : ∀ {A} (y : Y A) (a b), Hop a b → v y a = v y b) :
    ∃ g : M ⟶ P, ∀ ⦃A⦄ (y : Y A) (a m), g.app y m = v y a m := by
  obtain ⟨g,h⟩ := QC.exists_hom (fun y m n => ∃ a, n = v y a m)
    (by
      rintro _ _ y _ φ rfl m _ ⟨a,rfl⟩
      exact ⟨_, nat φ y a m⟩)
    (by
      rintro _ y m _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      apply QC.eq_of_fLocal
      apply (t.links a b).mono
      intro _ φ e
      rw [nat, nat]
      unfold Earlier.on
      rw [Linked.eq _ (step _) (e (f.naturality ..).symm)])
    (fun y => (t.covers.on f y).mono fun _ ⟨a⟩ => ⟨v _ a,fun _ => ⟨a,rfl⟩⟩)
  exact ⟨g, fun _ _ a _ => h _ ⟨a,rfl⟩⟩

lemma Thick.desc_ideal (t : N.Thick)
    (v : ∀ {A} (x : X A), N.good x → Ideal A)
    (nat : ∀ {A B} (φ : A ⟶ B) {x : X A} {y} (_ : X.map φ x = y) (hx hy),
      Ideal.map φ.hom (v x hx) = v y hy) :
    ∃ I : QIdeal X, ∀ ⦃A⦄ (x : X A) (hx), I.val x = v x hx := by
  let w {A} {x : X A} (a : N.Earlier x) := Ideal.map a.into.hom (v a.point a.good)
  have step {A} {x : X A} (a b : N.Earlier x) (h : Hop a b) : w a = w b := by
    obtain ⟨ψ,e,c⟩ := h
    unfold w
    rw [← c, idealMap_comp, nat ψ e _ b.good]
  have send {A} {x : X A} (a : N.Earlier x) {B} (φ : A ⟶ B) :
      Ideal.map φ.hom (w a) = w (a.send φ rfl) := (idealMap_comp ..).symm
  obtain ⟨I,h⟩ := QIdeal.exists_ideal (fun x I => ∃ a : N.Earlier x, I = w a)
    (by
      rintro _ _ φ x _ ⟨a,rfl⟩
      exact ⟨_, send a φ⟩)
    (by
      rintro _ x _ _ ⟨a,rfl⟩ ⟨b,rfl⟩
      obtain ⟨c,h⟩ := (t.links a b).exists_cover
      apply c.eq_ideal
      intro i
      rw [send, send]
      exact Linked.eq w step (h i rfl))
    (fun x => (t.covers x).mono fun _ ⟨a⟩ => ⟨_,a,rfl⟩)
  refine ⟨I, fun _ x hx => h _ _ ⟨N.itself hx, ?_⟩⟩
  exact (nat (𝟙 _) (X.map_id x) hx hx).symm

lemma Earlier.map_ideal (a : N.Earlier x) (I : QIdeal X) :
    Ideal.map a.into.hom (I.val a.point) = I.val x := by rw [← I.naturality, a.eqn]

lemma Covers.le_ideal {I J : QIdeal X} (h : N.Covers)
    (test : ∀ ⦃A⦄ (x : X A), N.good x → I.val x ≤ J.val x) : I ≤ J := by
  intro A x
  obtain ⟨c,hc⟩ := (h x).exists_cover
  apply c.le_ideal
  intro i
  obtain ⟨a⟩ := hc i
  rw [← I.naturality, ← J.naturality, ← a.map_ideal I, ← a.map_ideal J]
  exact Ideal.map_mono (test _ a.good)

lemma Covers.fg_ideal {I : QIdeal X} (h : N.Covers)
    (test : ∀ ⦃A⦄ (x : X A), N.good x → (I.val x).FG) : I.FG := by
  intro A x
  obtain ⟨c,hc⟩ := (h x).exists_cover
  apply c.fg_ideal
  intro i
  obtain ⟨a⟩ := hc i
  rw [← I.naturality, ← a.map_ideal I]
  exact (test _ a.good).map _

lemma Covers.hom_ext [FpqcSheaf Y] {f g : X ⟶ Y} (h : N.Covers)
    (test : ∀ ⦃A⦄ (x : X A), N.good x → f.app x = g.app x) : f = g := by
  apply Space.hom_ext
  intro A x
  apply FpqcSheaf.eq
  apply (h x).mono
  rintro _ φ ⟨a⟩
  rw [← f.naturality, ← g.naturality, ← a.eqn, f.naturality, g.naturality, test _ a.good]

end Net
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip
