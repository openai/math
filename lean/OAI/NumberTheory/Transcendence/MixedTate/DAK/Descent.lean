module

public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Skeletal
public import OAI.NumberTheory.Transcendence.Geo.Simplicial.Prism

/-!
# Čech descent for detection

If a map over B induces iso-up-to-average after base changes that
factor through a pointwise cover, so too for the map itself, even
with extra parameters. By the simplicial result applied to a
standard Čech resolution.
-/

@[expose] public section
noncomputable section

open CategoryTheory Simplicial

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK

variable {D : Type*} [Category* D] {X Y Z B W V : Space D}

namespace Space

/-- Base change along w, as an explicit space of pairs. -/
@[implicit_reducible]
def pull (w : W ⟶ B) (x : X ⟶ B) : Space D where
  obj a := {z : W.obj a × X.obj a // w.app a z.1 = x.app a z.2}
  map f := ↾fun z => ⟨(W.map f z.1.1, X.map f z.1.2),
    by rw [w.naturality_apply, x.naturality_apply, z.2]⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun z =>
    Subtype.ext (Prod.ext (by simp) (by simp))
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun z =>
    Subtype.ext (Prod.ext (by simp) (by simp))

def bc (w : W ⟶ B) {x : X ⟶ B} {y : Y ⟶ B} (f : X ⟶ Y) (h : f ≫ y = x) :
    pull w x ⟶ pull w y :=
  hom (fun a z => ⟨(z.1.1, f.app a z.1.2), z.2.trans (congr h a _).symm⟩)
    (fun _ _ i _ => Subtype.ext (Prod.ext rfl (f.naturality_apply i _)))

end Space
open Space

namespace Aug

open SC

variable {S T : SSet.{0}} {A C : Type}

def aug (p : S _⦋0⦌ → A) (h : ∀ x, p (S.δ 0 x) = p (S.δ 1 x)) : chains S ⟶ qcell A 0 :=
  mapCocycle (by decide) (fun x => Finsupp.singleAddHom (p x))
    (cocycle_zero _ fun x => by rw [h])

lemma aug_single (p : S _⦋0⦌ → A) (h) (x) (a) :
    (aug p h).f 0 (single S (by decide) x a) =
      Cx.single.mk 0 (Finsupp.single (p x) a) := by
  rw [aug, mapCocycle_single]
  rfl

lemma naturality {p : S _⦋0⦌ → A} {q : T _⦋0⦌ → C} (f : S ⟶ T) (g : A → C)
    (h : ∀ x, q (f.app _ x) = g (p x)) (hp hq) :
    chainsMap f ≫ aug q hq = aug p hp ≫ qcell.map 0 g :=
  to_single_ext ℚ S (n := 0) (by decide) fun x a => by
    simp [chainsMap, aug_single, h, qcell.map]

def sectionMap (s : A → S _⦋0⦌) : qcell A 0 ⟶ chains S :=
  Cx.single.desc (Finsupp.liftAddHom fun x => single S (by decide) (s x))
    (fun _ => (chain_isLE ℚ S).cycle _)

lemma sectionMap_single (s : A → S _⦋0⦌) (x) (a) :
    (sectionMap s).f 0 (Cx.single.mk 0 (Finsupp.single x a)) =
      single S (by decide) (s x) a := by simp [sectionMap]

-- Same formula as SC.coneHomotopy, augmented version.
def homotopy (p : S _⦋0⦌ → A) (h : ∀ x, p (S.δ 0 x) = p (S.δ 1 x))
    (s : A → S _⦋0⦌)
    (c : ∀ n, S _⦋n⦌ → S _⦋n+1⦌)
    (head : ∀ n x, S.δ 0 (c n x) = x)
    (base : ∀ x, S.δ 1 (c 0 x) = s (p x))
    (step : ∀ n (j : Fin (n+2)) x, S.δ j.succ (c (n+1) x) = c n (S.δ j x)) :
    Cx.Homotopy (.id _) ((sectionMap s).comp (aug p h)) := by
  refine chainHomotopy _ _ (fun _ x => single S (by omega) (c _ x)) ?_ ?_
  · intro x a
    rw [d_single, Fin.sum_univ_two, head, base]
    simp [aug_single, sectionMap_single, sub_eq_add_neg]
  · intro n x a
    rw [Cx.Hom.comp_f, AddMonoidHom.comp_apply,
      (Cx.single.subsingleton (by omega : -((n+1:ℕ):ℤ) ≠ 0)).allEq ((aug p h).f _ _) 0,
      map_zero, sub_zero, d_single, Fin.sum_univ_succ, head]
    simp only [Fin.val_zero, Fin.val_succ, step, Nat.cast_add, Nat.cast_one,
      Nat.cast_zero, Cx.sign_zero, one_smul, Cx.sign_add, Cx.sign_one, mul_neg_one, neg_smul,
      Finset.sum_neg_distrib, add_assoc, neg_add_cancel, add_zero]
    rfl

lemma qiso (p : S _⦋0⦌ → A) (h : ∀ x, p (S.δ 0 x) = p (S.δ 1 x))
    (s : A → S _⦋0⦌) (ps : ∀ x, p (s x) = x)
    (c : ∀ n, S _⦋n⦌ → S _⦋n+1⦌)
    (head : ∀ n x, S.δ 0 (c n x) = x)
    (base : ∀ x, S.δ 1 (c 0 x) = s (p x))
    (step : ∀ n (j : Fin (n+2)) x, S.δ j.succ (c (n+1) x) = c n (S.δ j x)) :
    (aug p h).Qiso := by
  refine qiso_of_inverse _ (sectionMap s) (fun _ => ?_) (fun _ => ?_)
  · rw [← (homotopy p h s c head base step).H_eq, Cx.Hom.id_H]
  · have : (aug p h).comp (sectionMap s) = .id _ :=
      qcell.ext fun _ => by simp [qcell.gen, sectionMap_single, aug_single, ps]
    rw [this, Cx.Hom.id_H]

end Aug

namespace Cech

variable (Z : Space D) (p : V ⟶ B) (x : X ⟶ B)

@[ext]
structure Word (a : D) (n : ℕ) where
  z : Z.obj a
  b : B.obj a
  letter : Fin (n+1) → V.obj a
  eq i : p.app a (letter i) = b

@[implicit_reducible]
def words (n : ℕ) : Space D where
  obj a := Word Z p a n
  map f := ↾fun w => ⟨Z.map f w.z, B.map f w.b, fun i => V.map f (w.letter i),
    fun i => by rw [p.naturality_apply, w.eq]⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun w =>
    Word.ext (by simp) (by simp) (by simp)
  map_comp _ _ := ConcreteCategory.hom_ext _ _ fun w =>
    Word.ext (by simp) (by simp) (by simp)

def base (n : ℕ) : words Z p n ⟶ B :=
  hom (fun _ w => w.b) (by intros; rfl)

def firstLetter (n : ℕ) : words Z p n ⟶ V :=
  hom (fun _ w => w.letter 0) (by intros; rfl)

/-- The augmented space resolves Z × X by adding letters in V over X.
Standard Čech object: n+1 independent lifts, simplicial by reindexing. -/
@[implicit_reducible]
def resolution : SSpace D where
  obj a := {
    obj n := (pull (base Z p n.unop.len) x).obj a
    map f := ↾fun w => ⟨(⟨w.1.1.z, w.1.1.b, w.1.1.letter ∘ f.unop,
      fun _ => w.1.1.eq _⟩, w.1.2), w.2⟩
    map_id _ := rfl
    map_comp _ _ := rfl }
  map f := {
    app n := (pull (base Z p n.unop.len) x).map f
    naturality _ _ _ := rfl }
  map_id _ := NatTrans.ext (funext fun n => (pull (base Z p n.unop.len) x).map_id _)
  map_comp _ _ := NatTrans.ext (funext fun n => (pull (base Z p n.unop.len) x).map_comp _ _)

open SSpace

def vertex (a) : ((resolution Z p x).obj a) _⦋0⦌ → (Z ×ₚ X).obj a :=
  fun w => (w.1.1.z, w.1.2)

def aug : total (resolution Z p x) ⟶ qfree (Z ×ₚ X) 0 where
  app a := Aug.aug (vertex Z p x a) (fun _ => rfl)
  naturality a b f := Aug.naturality ((resolution Z p x).map f) ((Z ×ₚ X).map f)
    (p := vertex Z p x a) (q := vertex Z p x b) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

variable {x} {y : Y ⟶ B}

def arrow (f : X ⟶ Y) (h : f ≫ y = x) :
    resolution Z p x ⟶ resolution Z p y where
  app a := {
    app n := (bc (base Z p n.unop.len) f h).app a
    naturality _ _ _ := rfl }
  naturality _ _ i := NatTrans.ext (funext fun n => (bc (base Z p n.unop.len) f h).naturality i)

lemma naturality (f : X ⟶ Y) (h : f ≫ y = x) :
    totalMap (arrow Z p f h) ≫ aug Z p y = aug Z p x ≫ qfree.map (whisk Z f) 0 :=
  NatTrans.ext (funext fun a => Aug.naturality ((arrow Z p f h).app a)
    ((whisk Z f).app a) (p := vertex Z p x a) (q := vertex Z p y a)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl))

variable (x)

lemma simplex_ext {a} {n : ℕ} {v w : ((resolution Z p x).obj a) _⦋n⦌}
    (hz : v.1.1.z = w.1.1.z) (hx : v.1.2 = w.1.2)
    (hl : ∀ i, v.1.1.letter i = w.1.1.letter i) : v = w :=
  Subtype.ext (Prod.ext (Word.ext hz (v.2.trans ((congrArg (x.app a) hx).trans w.2.symm))
    (funext hl)) hx)

lemma weq_aug (F : Probe D) (hp : ∀ a, Function.Surjective (p.app a)) :
    F.Weq (aug Z p x) := by
  apply F.qiso
  intro a
  choose s hs using hp a
  let S := (resolution Z p x).obj a
  let start : (Z ×ₚ X).obj a → S _⦋0⦌ := fun z =>
    ⟨(⟨z.1, x.app a z.2, fun _ => s (x.app a z.2), fun _ => hs _⟩, z.2), rfl⟩
  let c (n) (w : S _⦋n⦌) : S _⦋n+1⦌ :=
    ⟨(⟨w.1.1.z, w.1.1.b, Fin.cons (α := fun _ => V.obj a) (s (x.app a w.1.2)) w.1.1.letter, by
      intro i
      cases i using Fin.cases with
      | zero => exact (hs _).trans w.2.symm
      | succ i => rw [Fin.cons_succ, w.1.1.eq]⟩, w.1.2), w.2⟩
  refine Aug.qiso (vertex Z p x a) (fun _ => rfl) start (fun _ => rfl) c ?_ ?_ ?_
  · intro n w
    refine simplex_ext Z p x rfl rfl fun i => ?_
    change Fin.cons (α := fun _ => V.obj a) (s (x.app a w.1.2)) w.1.1.letter (Fin.succAbove 0 i) = _
    rw [Fin.succAbove_zero, Fin.cons_succ]
  · intro w
    refine simplex_ext Z p x rfl rfl fun i => ?_
    change Fin 1 at i
    rw [Subsingleton.elim i (0 : Fin 1)]
    rfl
  · intro n j w
    refine simplex_ext Z p x rfl rfl fun i => ?_
    let u := s (x.app a w.1.2)
    let l := w.1.1.letter
    change Fin.cons (α := fun _ => V.obj a) u l (j.succ.succAbove i) = Fin.cons (α := fun _ => V.obj a) u (l ∘ j.succAbove) i
    cases i using Fin.cases with
    | zero => rw [Fin.succ_succAbove_zero]; rfl
    | succ i => rw [Fin.succ_succAbove_succ, Fin.cons_succ, Fin.cons_succ]; rfl

end Cech

namespace Probe

open Cech

lemma tests_descent {G : Type*} [Fintype G] [Group G] (F : Probe D)
    (p : V ⟶ B) (hp : ∀ a, Function.Surjective (p.app a))
    (x : X ⟶ B) (y : Y ⟶ B) (f : X ⟶ Y) (hf : f ≫ y = x)
    (u : G → (X ⟶ X)) (hx : ∀ g, u g ≫ x = x)
    (hu : ∀ g, u g ≫ f = f) (hm : ∀ g g', u (g*g') = u g' ≫ u g)
    (h : ∀ (W : Space D) (w : W ⟶ B) (l : W ⟶ V), l ≫ p = w →
      F.Tests (bc w f hf) (fun g => bc w (u g) (hx g)))
    (Z : Space D) : F.Tests (whisk Z f) (fun g => whisk Z (u g)) := by
  rw [F.tests_iff _ _ 0]
  refine (F.detect_congr _ _ (weq_aug Z p x F hp) (weq_aug Z p y F hp)
    (naturality Z p f hf) (fun g => naturality Z p _ (hx g))).mp ?_
  apply SSpace.detect
  · intro g
    refine NatTrans.ext (funext fun a => NatTrans.ext (funext fun _ =>
      ConcreteCategory.hom_ext _ _ fun z => ?_))
    apply Subtype.ext
    exact Prod.ext rfl
      (Space.congr (hu g) a z.1.2)
  · intro g g'
    refine NatTrans.ext (funext fun a => NatTrans.ext (funext fun _ =>
      ConcreteCategory.hom_ext _ _ fun z => ?_))
    apply Subtype.ext
    exact Prod.ext rfl
      (Space.congr (hm g g') a z.1.2)
  · intro n
    exact h _ (base Z p n) (firstLetter Z p n)
      (Space.ext fun _ w => w.eq 0)

end Probe
end OAI.NumberTheory.Transcendence.MixedTate.DAK
