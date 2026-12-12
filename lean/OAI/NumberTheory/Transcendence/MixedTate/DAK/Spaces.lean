module

public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Probe
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Spaces and pairs in a probe

Space here just means presheaf of sets. We'll work with concrete products
and natural transformations frequently, so give some low-overhead
definitions. Then rational linearization in one degree `qfree` and
associated motive `Probe.M` (just terminology for a vector space).
Same for pairs (ordinary mapping cone on the linearizations).
-/

@[expose] public section
noncomputable section

open CategoryTheory
open Function (Bijective)

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK

abbrev Space (C : Type*) [Category* C] := C ⥤ Type

variable {C : Type*} [Category* C] {X Y Z W : Space C}

namespace Space

lemma ext {f g : X ⟶ Y} (h : ∀ a x, f.app a x = g.app a x) : f = g :=
  NatTrans.ext (funext fun a => ConcreteCategory.hom_ext _ _ (h a))

lemma congr {f g : X ⟶ Y} (h : f = g) (a x) : f.app a x = g.app a x := by subst g; rfl

/-- Convenient constructor for natural transformations. -/
def hom (f : ∀ a, X.obj a → Y.obj a)
    (h : ∀ ⦃a b⦄ (i : a ⟶ b) (x), f b (X.map i x) = Y.map i (f a x)) : X ⟶ Y where
  app a := ↾(f a)
  naturality _ _ i := ConcreteCategory.hom_ext _ _ (h i)

/-- Concrete product. -/
@[implicit_reducible] def prod (X Y : Space C) : Space C where
  obj a := X.obj a × Y.obj a
  map f := ↾fun x => (X.map f x.1, Y.map f x.2)
  map_id _ := by rw [X.map_id, Y.map_id]; rfl
  map_comp _ _ := by rw [X.map_comp, Y.map_comp]; rfl

scoped infixr:76 " ×ₚ " => Space.prod

theorem prod_map {a b : C} (f : a ⟶ b) (x) :
    (X ×ₚ Y).map f x = (X.map f x.1, Y.map f x.2) := rfl

def p1 (X Y : Space C) : X ×ₚ Y ⟶ X := hom (fun _ => Prod.fst) (by intros; rfl)

def p2 (X Y : Space C) : X ×ₚ Y ⟶ Y := hom (fun _ => Prod.snd) (by intros; rfl)

def pair (f : X ⟶ Y) (g : X ⟶ Z) : X ⟶ Y ×ₚ Z :=
  hom (fun a x => (f.app a x, g.app a x))
    (fun _ _ i x => Prod.ext (f.naturality_apply i x) (g.naturality_apply i x))

@[simp] lemma p1_app (a x) : (p1 X Y).app a x = x.1 := rfl
@[simp] lemma p2_app (a x) : (p2 X Y).app a x = x.2 := rfl
lemma pair_app (f : X ⟶ Y) (g : X ⟶ Z) (a x) :
    (pair f g).app a x = (f.app a x, g.app a x) := rfl

@[simp] lemma pair_p1 (f : X ⟶ Y) (g : X ⟶ Z) : pair f g ≫ p1 _ _ = f := rfl
@[simp] lemma pair_p2 (f : X ⟶ Y) (g : X ⟶ Z) : pair f g ≫ p2 _ _ = g := rfl
lemma pair_unique (f : X ⟶ Y ×ₚ Z) : pair (f ≫ p1 _ _) (f ≫ p2 _ _) = f := rfl

def whisk (Z : Space C) (f : X ⟶ Y) : Z ×ₚ X ⟶ Z ×ₚ Y :=
  pair (p1 _ _) (p2 _ _ ≫ f)

lemma whisk_app (f : X ⟶ Y) (a x) : (whisk Z f).app a x = (x.1, f.app a x.2) := rfl

/-- Constant singleton. -/
@[implicit_reducible] def pt (C : Type*) [Category* C] : Space C :=
  (Functor.const C).obj Unit

def aug (X : Space C) : X ⟶ pt C :=
  hom (fun _ _ => ()) (by intros; rfl)

end Space
open Space

/-! ## Single-degree rational free complex -/

open Cx (single)

abbrev qcell (A : Type) (n : ℤ) : Cx := single n (A →₀ ℚ)

namespace qcell

variable {n : ℤ} {A B : Type} {P : Cx} [P.Scalar ℚ]

def gen (n : ℤ) (a : A) : (qcell A n).E n :=
  single.mk n (Finsupp.single a 1)

@[simp] lemma val_gen (a : A) : single.val (gen n a) = Finsupp.single a 1 := rfl

def map (n : ℤ) (f : A → B) : qcell A n ⟶ qcell B n :=
  single.map n (Finsupp.mapDomain.addMonoidHom f)

lemma val_map {i : ℤ} (f : A → B) (x) :
    single.val ((map n f).f i x) = Finsupp.mapDomain f (single.val x) := rfl

@[simp] lemma map_gen (f : A → B) (a : A) :
    (map n f).f n (gen n a) = gen n (f a) :=
  single.ext (by rw [val_map, val_gen, val_gen, Finsupp.mapDomain_single])

@[elab_as_elim]
lemma induction {motive : (qcell A n).E n → Prop} (x : (qcell A n).E n)
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x+y))
    (smul : ∀ (q : ℚ) x, motive x → motive (q • x)) (gen : ∀ a, motive (gen n a)) : motive x := by
  rw [← single.mk_val x]
  induction single.val x using Finsupp.induction_linear with
  | zero => simpa
  | add _ _ h1 h2 => rw [map_add]; exact add _ _ h1 h2
  | single a q =>
    rw [show single.mk n (Finsupp.single a q) = q • qcell.gen n a from
      single.ext (by simp [Finsupp.smul_single])]
    exact smul _ _ (gen a)

lemma ext {f g : qcell A n ⟶ P} (h : ∀ a, f.f n (gen n a) = g.f n (gen n a)) :
    f = g := by
  apply single.desc_ext
  intro x
  induction single.mk n x using induction with
  | zero => simp
  | add _ _ h1 h2 => rw [map_add, map_add, h1, h2]
  | smul _ _ h => rw [map_rat_smul, map_rat_smul, h]
  | gen a => exact h a

def desc (v : A → P.E n) (h : ∀ a, P.Cycle (v a)) : qcell A n ⟶ P :=
  single.desc (Finsupp.linearCombination ℚ v).toAddMonoidHom fun x => by
    dsimp
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h1 h2 => rw [map_add]; exact h1.add h2
    | single a _ => rw [Finsupp.linearCombination_single]; exact (h a).smul _

@[simp] lemma desc_gen (v : A → P.E n) (h : ∀ a, P.Cycle (v a)) (a) :
    (desc v h).f n (gen n a) = v a := by simp [desc, gen]

end qcell

@[implicit_reducible]
def qfree (X : Space C) (n : ℤ) : C ⥤ Cx where
  obj a := qcell (X.obj a) n
  map f := qcell.map n (X.map f)
  map_id _ := qcell.ext (by simp)
  map_comp _ _ := qcell.ext (by simp)

namespace qfree

variable {n : ℤ} {P : C ⥤ Cx} [Cx.ScalarF ℚ P]

instance : Cx.ScalarF ℚ (qfree X n) where
  scalar a := inferInstanceAs ((qcell (X.obj a) n).Scalar ℚ)
  linear f := Cx.Hom.linear_rat (qcell.map n (X.map f))

def gen (X : Space C) (n) {a} (x : X.obj a) : ((qfree X n).obj a).E n := qcell.gen n x

@[simp] lemma gen_nat {a b} (i : a ⟶ b) (x : X.obj a) :
    ((qfree X n).map i).f n (gen X n x) = gen X n (X.map i x) :=
  qcell.map_gen (X.map i) _

lemma ext {f g : qfree X n ⟶ P}
    (h : ∀ a x, (f.app a).f n (gen X n x) = (g.app a).f n (gen X n x)) :
    f = g :=
  NatTrans.ext (funext fun a => qcell.ext (h a))

def map (f : X ⟶ Y) (n) : qfree X n ⟶ qfree Y n where
  app a := qcell.map n (f.app a)
  naturality _ _ i := qcell.ext fun x => by simp [qfree]

@[simp] lemma map_gen (f : X ⟶ Y) {a} (x : X.obj a) :
    ((map f n).app a).f n (gen X n x) = gen Y n (f.app a x) :=
  qcell.map_gen _ _

@[simp] lemma map_id (X : Space C) (n) : map (𝟙 X) n = 𝟙 _ := ext (by simp)
lemma map_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n) : map (f ≫ g) n = map f n ≫ map g n :=
  ext (by simp)

def desc (v : ∀ a, X.obj a → (P.obj a).E n) (h : ∀ a x, (P.obj a).Cycle (v a x))
    (N : ∀ ⦃a b⦄ (i : a ⟶ b) x, v b (X.map i x) = (P.map i).f n (v a x)) : qfree X n ⟶ P where
  app a := qcell.desc (v a) (h a)
  naturality _ _ i := qcell.ext (by simp [qfree, N])

@[simp] lemma desc_gen (v : ∀ a, X.obj a → (P.obj a).E n) (h N) {a} (x : X.obj a) :
    ((desc v h N).app a).f n (gen X n x) = v a x :=
  qcell.desc_gen _ (h a) _

end qfree

variable {X' Y' Z' : Space C}
variable {f : X' ⟶ X} {g : Y' ⟶ Y} {k : Z' ⟶ Z}
variable {a : X' ⟶ Y'} {b : X ⟶ Y} {c : Y' ⟶ Z'} {d : Y ⟶ Z}

abbrev qrel (f : X' ⟶ X) (n : ℤ) : C ⥤ Cx :=
  Cx.coneF (qfree.map f n)

namespace qrel

def map (s : CommSq f a b g) (n) : qrel f n ⟶ qrel g n :=
  Cx.coneF.map (qfree.map a n) (qfree.map b n)
    (by rw [← qfree.map_comp, ← qfree.map_comp, s.w])

lemma map_id (s : CommSq f (𝟙 _) (𝟙 _) f) (n) : map s n = 𝟙 _ := by
  simp only [map, qfree.map_id]
  rfl

lemma map_comp (s : CommSq f a b g) (t : CommSq g c d k) (n) :
    map (s.vert_comp t) n = map s n ≫ map t n := by
  simp only [map, qfree.map_comp]
  rfl

end qrel

namespace Probe

variable (F : Probe C)

abbrev M (X : Space C) (n i : ℤ) := F.H (qfree X n) i

def push (f : X ⟶ Y) (n i) : F.M X n i →+ F.M Y n i :=
  F.map (qfree.map f n) i

@[simp] lemma push_id (X : Space C) (n i) : F.push (𝟙 X) n i = .id _ := by
  simp [push]

lemma push_comp (f : X ⟶ Y) (g : Y ⟶ Z) (n i) :
    F.push (f ≫ g) n i = (F.push g n i).comp (F.push f n i) := by
  unfold push
  rw [qfree.map_comp, F.map_comp]

lemma push_push (f : X ⟶ Y) (g : Y ⟶ Z) {n i} (x) :
    F.push g n i (F.push f n i x) = F.push (f ≫ g) n i x := by rw [push_comp]; rfl

lemma push_sq (s : CommSq f a b g) {n i} (x) :
    F.push b n i (F.push f n i x) = F.push g n i (F.push a n i x) := by
  rw [push_push, push_push, s.w]

lemma push_bijective (f : X ⟶ Y) (h : ∀ a, Bijective (f.app a)) (n i) :
    Bijective (F.push f n i) := by
  have _ a : IsIso (f.app a) := (isIso_iff_bijective _).mpr (h a)
  have := NatIso.isIso_of_isIso_app f
  rw [Function.bijective_iff_has_inverse]
  exact ⟨F.push (inv f) n i, fun _ => by simp [push_push], fun _ => by simp [push_push]⟩

abbrev Rel (f : X' ⟶ X) (n i) := F.H (qrel f n) i

def toRel (f : X' ⟶ X) (n i) : F.M X n i →+ F.Rel f n i :=
  F.map (Cx.coneF.ι _) i

def boundary (f : X' ⟶ X) (n) ⦃i j⦄ (h : i+1=j) : F.Rel f n i →+ F.M X' n j :=
  F.connect _ h

lemma relLES (f : X' ⟶ X) (n) : Cx.LES (F.push f n) (F.toRel f n) (F.boundary f n) :=
  F.coneLES _

def rel (s : CommSq f a b g) (n i) : F.Rel f n i →+ F.Rel g n i :=
  F.map (qrel.map s n) i

@[simp] lemma rel_id (s : CommSq f (𝟙 _) (𝟙 _) f) (n i) :
    F.rel s n i = .id _ := by rw [rel, qrel.map_id, map_id]

lemma rel_comp (s : CommSq f a b g) (t : CommSq g c d k) (n i) :
    F.rel (s.vert_comp t) n i = (F.rel t n i).comp (F.rel s n i) := by
  unfold rel
  rw [qrel.map_comp, map_comp]

lemma rel_rel (s : CommSq f a b g) (t : CommSq g c d k) {n i} (x) :
    F.rel t n i (F.rel s n i x) = F.rel (s.vert_comp t) n i x := by rw [rel_comp]; rfl

lemma rel_congr {a' : X' ⟶ Y'} {b' : X ⟶ Y} {s : CommSq f a b g} {t : CommSq f a' b' g}
    (ha : a = a') (hb : b = b') {n i} : F.rel s n i = F.rel t n i := by
  subst a' b'; rfl

lemma relMaps (s : CommSq f a b g) (n) :
    (F.relLES f n).Maps (F.relLES g n) (F.push a n) (F.push b n) (F.rel s n) :=
  F.coneMaps _ _ (by rw [← qfree.map_comp, ← qfree.map_comp, s.w])

lemma toRel_nat (s : CommSq f a b g) {n i} (x) :
    F.toRel g n i (F.push b n i x) = F.rel s n i (F.toRel f n i x) :=
  DFunLike.congr_fun ((F.relMaps s n).comm_g i) x

lemma boundary_nat (s : CommSq f a b g) {n i j} (h : i+1=j) (x) :
    F.boundary g n h (F.rel s n i x) = F.push a n j (F.boundary f n h x) :=
  DFunLike.congr_fun ((F.relMaps s n).comm_δ h) x

end Probe
end OAI.NumberTheory.Transcendence.MixedTate.DAK
