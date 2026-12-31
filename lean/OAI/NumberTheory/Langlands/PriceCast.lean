module

public import OAI.NumberTheory.Langlands.GraphDelta
public import OAI.NumberTheory.Langlands.TriCat.Stable.Full
public import OAI.NumberTheory.Langlands.Price.RelationDef
public import OAI.NumberTheory.Langlands.Price.SumPrice
import OAI.NumberTheory.Langlands.PriceCuts
public import OAI.NumberTheory.Langlands.TriCat.StableOrth

/-!
# Pointwise prices for diagrams with varying vertex categories

For a quiver, in stable subcategories of a common stable ambient enhancement.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.TriCat

open CategoryTheory Limits
open scoped ZeroObject

/-- Stable full subcategory. -/
structure Subworld (C : TriCat) where
  prop : ObjectProperty C
  stable : C.Stable prop

namespace Subworld

variable {C : TriCat} (S : Subworld C)

def cat := S.stable.full

def inc : S.cat ⥤ C := S.prop.ι

instance : S.inc.Full := inferInstanceAs S.prop.ι.Full
instance : S.inc.Faithful := inferInstanceAs S.prop.ι.Faithful

theorem exact : Exact S.inc := fun _ _ _ _ _ t => t

variable {D : TriCat}

def lift (F : D ⥤ C) (h : ∀ X, S.prop (F.obj X)) : D ⥤ S.cat :=
  S.prop.lift F h

lemma exact_lift {F : D ⥤ C} (e : Exact F) (h : ∀ X, S.prop (F.obj X)) :
    Exact (S.lift F h) :=
  fun _ _ _ _ _ t => e t

def top (C : TriCat) : Subworld C := ⟨fun _ => True, stable_true⟩

end Subworld

end OAI.NumberTheory.Langlands.TriCat

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory DG

/-- Assignment of a stable subcategory to each vertex. -/
structure Cast (G : DG.Graph) (D : DGCat.{0}) [Stable D] where
  atVtx : G.Obj → TriCat.Subworld D.triCat

namespace Cast

variable {G : DG.Graph} {D : DGCat.{0}} [Stable D] (R : Cast G D)

def all : TriCat.Subworld (G.shape ⤇ D).triCat where
  prop X := ∀ i, (R.atVtx i).prop (X.ob i)
  stable := TriCat.stable_forall fun i => (R.atVtx i).stable.comap (vert (K := G.shape) D i).exact

abbrev v (i : G.Obj) := (R.atVtx i).cat
abbrev cat := R.all.cat

def ev (i : G.Obj) : R.cat ⥤ R.v i :=
  (R.atVtx i).lift (R.all.inc ⋙ (vert (K := G.shape) D i).h) (fun X => X.2 i)

lemma exact (i : G.Obj) : TriCat.Exact (R.ev i) :=
  (R.atVtx i).exact_lift (R.all.exact.comp (vert (K := G.shape) D i).exact) _

variable (P : ∀ i, Price (R.v i))

def Compatible : Prop :=
  ∀ ⦃i j⦄, G.edge i j → (P i).PairBound (P j) (R.atVtx i).inc (R.atVtx j).inc 0

variable {P}

lemma orth (h : R.Compatible P) {p} {X Y : R.cat}
    (x : ∀ i, (P i).High p ((R.ev i).obj X))
    (y : ∀ i, (P i).Low p ((R.ev i).obj Y)) (f : X ⟶ Y) : f = 0 := by
  obtain ⟨Y',s⟩ := R.cat.exists_loop Y
  have d : G.DeltaSurj X.1 Y'.1 := by
    intro b
    refine ⟨fun _ => 0, ?_⟩
    intro i j e
    rw [Limits.zero_comp, Limits.comp_zero, sub_zero]
    exact (h e (x i) ((P j).low_shift (s.map (R.exact j)) (y j) (by linarith)) _).symm
  have a := (G.detect_iff_right (s.map R.all.exact)).mpr d
  apply R.all.prop.hom_ext
  apply a
  intro i
  exact (R.atVtx i).inc.congr_map ((P i).orth (x i) (y i) ((R.ev i).map f))

def form (A : ∀ i, R.v i) (b : ∀ {i j}, G.edge i j → ((A i).obj ⟶ (A j).obj)) : R.cat :=
  ⟨G.ofArms (fun i => (A i).obj) b, fun i => (A i).property⟩

lemma cone_low {p} {Y X : R.cat} (f : Y ⟶ X)
    (t : ∀ i, ∃ (B : R.v i) (b : (R.ev i).obj X ⟶ B),
      (R.v i).tri ((R.ev i).map f) b ∧ (P i).Low p B) :
    ∃ Z, (∀ i, (P i).Low p ((R.ev i).obj Z)) ∧ R.cat.ext Y X Z := by
  obtain ⟨Z,g,k⟩ := R.cat.cone f
  refine ⟨Z,fun i => ?_,k.ext⟩
  obtain ⟨_,_,u,l⟩ := t i
  obtain ⟨e,-⟩ := u.cone_iso (R.exact i k)
  exact (P i).low_iso l e

lemma glue {X : R.cat} (A : ∀ i, R.v i) (a : ∀ i, A i ⟶ (R.ev i).obj X)
    (k : ∀ i j (e : G.edge i j), ∃ b, b ≫ (a j).hom = (a i).hom ≫ X.1.arm (G.arrow_gen e)) :
    ∃ (b : ∀ {i j}, G.edge i j → ((A i).obj ⟶ (A j).obj)) (f : R.form A b ⟶ X),
      ∀ i, (R.ev i).map f = a i := by
  choose b bk using k
  let Y := R.form A (b _ _)
  have w {i j} (e : G.edge i j) :
      Y.1.arm (G.arrow_gen e) ≫ (a j).hom = (a i).hom ≫ X.1.arm (G.arrow_gen e) := by
    unfold Y form
    rw [G.ofArms_arm]
    exact bk i j e
  obtain ⟨f,ef⟩ := G.full (X := Y.1) (Y := X.1) (fun i => (a i).hom) w
  exact ⟨b _ _,⟨f⟩,fun i => (R.atVtx i).prop.hom_ext (ef i)⟩

lemma cut (h : R.Compatible P) (p) (X : R.cat) :
    ∃ Y Z, (∀ i, (P i).High p ((R.ev i).obj Y)) ∧
      (∀ i, (P i).Low p ((R.ev i).obj Z)) ∧ R.cat.ext Y X Z := by
  let A i := (P i).upper p ((R.ev i).obj X)
  choose a b t using fun i => ((P i).cut p ((R.ev i).obj X)).ext
  obtain ⟨c,f,e⟩ := R.glue (X := X) A a (fun i j g => by
    apply ((R.atVtx j).exact (t j)).lift
    exact h g ((P i).upper_high _ _) (by rw [sub_zero]; exact (P j).lower_low _ _) _)
  obtain ⟨Z,l,k⟩ := R.cone_low (P := P) (p := p) f (fun i => by
    rw [e i]
    exact ⟨_,_,t i,(P i).lower_low _ _⟩)
  exact ⟨_,_,fun i => (P i).upper_high _ _,l,k⟩

theorem exists_pointwise [Fintype G.Obj] (h : R.Compatible P) :
    ∃ Q : Price R.cat, Q.SumPrice P R.ev :=
  exists_sumPrice P R.ev R.exact (fun _ _ _ => R.orth h) (R.cut h)

end Cast
end OAI.NumberTheory.Langlands.Price
