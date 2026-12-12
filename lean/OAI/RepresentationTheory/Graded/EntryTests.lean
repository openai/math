import OAI.CategoryTheory.DG.DGCat.Limits
import OAI.RepresentationTheory.Algebraic.Coaction

/-!
Matrix entry tests for morphisms and their compatibility with composition and tensor products.
-/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open _root_.CategoryTheory MonoidalCategory OAI.Algebra.BigradedComplex Algebraic
open OAI.CategoryTheory.DG OAI.CategoryTheory.BigradedDG OAI.CategoryTheory.DGCat

abbrev chainMap {A B : Cochain} (a : A ⟶ B) : A →ₗ[ℂ] B := CochainMap.map a

structure EntryTest (D : DGCat) (A : Cochain) (I : Type) where
  indexes : D.Obj → I → Prop
  entry {x y : D.Obj} {i j : I} : indexes x i → indexes y j → (D.homComplex x y ⟶ A)
  sep {x y : D.Obj} {u v : (D.homComplex x y)}
      (h : ∀ {i j} (xi : indexes x i) (yj : indexes y j), chainMap (entry xi yj) u = chainMap (entry xi yj) v) :
    u = v

namespace EntryTest

variable {D E G : DGCat} {A B C : Cochain} {I J K : Type}

abbrev objMap (f : D ⟶ E) := DGFunctor.obj f

abbrev homMap (f : D ⟶ E) (x y) : D.homComplex x y ⟶ E.homComplex (objMap f x) (objMap f y) :=
  DGFunctor.map f x y

structure Witness (m : EntryTest D A I) (n : EntryTest E B J)
    (f : D ⟶ E) (a : A ⟶ B) (s : I → J) : Prop where
  push {x : D.Obj} {i : I} : m.indexes x i → n.indexes (objMap f x) (s i)
  full {x : D.Obj} {j : J} : n.indexes (objMap f x) j → ∃ i, m.indexes x i ∧ s i = j
  square {x y : D.Obj} {i j : I} (xi : m.indexes x i) (yj : m.indexes y j) :
    homMap f x y ≫ n.entry (push xi) (push yj) = m.entry xi yj ≫ a

variable {m : EntryTest D A I} {n : EntryTest E B J} {o : EntryTest G C K}

theorem Witness.ext {f g : D ⟶ E} {a b : A ⟶ B} {s t : I → J}
    (h : m.Witness n f a s) (k : m.Witness n g b t)
    (eq : ∀ x, objMap f x = objMap g x)
    (e : a = b) (si : ∀ i, s i = t i) : f = g := by
  subst b; obtain rfl := funext si
  cases f; cases g; dsimp only [objMap] at eq; obtain rfl := funext eq
  apply DGFunctor.ext'
  · rfl
  intro x y
  apply heq_of_eq
  apply CochainMap.eq_of_apply_eq
  intro u
  refine n.sep fun xi yj => ?_
  obtain ⟨_, hx, rfl⟩ := h.full xi
  obtain ⟨_, hy, rfl⟩ := h.full yj
  exact congrArg (fun r => chainMap r u) ((h.square hx hy).trans (k.square hx hy).symm)

theorem Witness.id (m : EntryTest D A I) : m.Witness m (𝟙 _) (𝟙 _) id :=
  ⟨fun h => h, fun h => ⟨_, h, rfl⟩, fun _ _ => rfl⟩

theorem Witness.comp {f : D ⟶ E} {g : E ⟶ G} {a : A ⟶ B} {b : B ⟶ C}
    {s : I → J} {t : J → K}
    (h : m.Witness n f a s) (k : n.Witness o g b t) :
    m.Witness o (f ≫ g) (a ≫ b) (t ∘ s) where
  push w := k.push (h.push w)
  full w := by
    obtain ⟨_, w', rfl⟩ := k.full w
    obtain ⟨_, w'', rfl⟩ := h.full w'
    exact ⟨_, w'', rfl⟩
  square {x y} _ _ xi yj := by
    change (homMap f x y ≫ homMap g _ _) ≫ o.entry (k.push (h.push xi)) (k.push (h.push yj)) = _
    rw [Category.assoc, k.square (h.push xi) (h.push yj), ← Category.assoc, h.square xi yj,
        Category.assoc]

def unit : EntryTest (𝟙_ DGCat) (𝟙_ Cochain) Unit where
  indexes _ _ := True
  entry _ _ := 𝟙 (𝟙_ Cochain)
  sep h := @h () () trivial trivial

def tensor (m : EntryTest D A I) (n : EntryTest E B J) :
    EntryTest (D ⊗ E) (A ⊗ B) (I × J) where
  indexes x i := m.indexes x.1 i.1 ∧ n.indexes x.2 i.2
  entry xi yj := m.entry xi.1 yj.1 ⊗ₘ n.entry xi.2 yj.2
  sep := by
    rintro ⟨x, x'⟩ ⟨y, y'⟩ u v h
    change TensorProduct ℂ (D.homComplex x y) (E.homComplex x' y') at u v

    have w {a b : J} (ha : n.indexes x' a) (hb : n.indexes y' b) (l : Module.Dual ℂ B) :
        contractRight (l ∘ₗ chainMap (n.entry ha hb)) u = contractRight (l ∘ₗ chainMap (n.entry ha hb)) v := by
      apply m.sep
      intro i j xi yj
      rw [← contractRight_map, ← contractRight_map]
      exact congrArg (contractRight l) (@h (i, a) (j, b) ⟨xi, ha⟩ ⟨yj, hb⟩)
    refine prodL_ext fun l => n.sep fun ha hb => dual_ext fun k => ?_
    change (k ∘ₗ chainMap (n.entry ha hb)) (contractLeft l u) = (k ∘ₗ chainMap (n.entry ha hb))
      (contractLeft l v)
    rw [← contractions_commute, ← contractions_commute, w ha hb k]

theorem Witness.tensor {D' E' : DGCat} {A' B' : Cochain} {I' J' : Type}
    {m' : EntryTest D' A' I'} {n' : EntryTest E' B' J'}
    {f : D ⟶ E} {g : D' ⟶ E'} {a : A ⟶ B} {b : A' ⟶ B'}
    {s : I → J} {t : I' → J'}
    (h : m.Witness n f a s) (k : m'.Witness n' g b t) :
    (m.tensor m').Witness (n.tensor n') (f ⊗ₘ g) (a ⊗ₘ b) (Prod.map s t) where
  push w := ⟨h.push w.1, k.push w.2⟩
  full := by
    rintro ⟨x, x'⟩ ⟨j, j'⟩ ⟨w, w'⟩
    obtain ⟨i, hi, rfl⟩ := h.full w
    obtain ⟨i', hi', rfl⟩ := k.full w'
    exact ⟨(i, i'), ⟨hi, hi'⟩, rfl⟩
  square := by
    intro x y i j xi yj
    change (homMap f x.1 y.1 ⊗ₘ homMap g x.2 y.2) ≫
      (n.entry (h.push xi.1) (h.push yj.1) ⊗ₘ n'.entry (k.push xi.2) (k.push yj.2)) =
      (m.entry xi.1 yj.1 ⊗ₘ m'.entry xi.2 yj.2) ≫ _
    rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
      h.square xi.1 yj.1, k.square xi.2 yj.2]

variable (m n o)

theorem beta :
    (m.tensor n).Witness (n.tensor m) (β_ _ _).hom (β_ _ _).hom Prod.swap where
  push w := ⟨w.2, w.1⟩
  full {_ j} w := ⟨j.swap, ⟨w.2, w.1⟩, rfl⟩
  square xi yj := (BraidedCategory.braiding_naturality
    (m.entry xi.1 yj.1) (n.entry xi.2 yj.2)).symm

theorem assoc :
    ((m.tensor n).tensor o).Witness (m.tensor (n.tensor o)) (α_ _ _ _).hom (α_ _ _ _).hom
      (fun k => (k.1.1, k.1.2, k.2)) where
  push w := ⟨w.1.1, w.1.2, w.2⟩
  full {_ j} w := ⟨((j.1, j.2.1), j.2.2), ⟨⟨w.1, w.2.1⟩, w.2.2⟩, rfl⟩
  square xi yj := (associator_naturality
    (m.entry xi.1.1 yj.1.1) (n.entry xi.1.2 yj.1.2) (o.entry xi.2 yj.2)).symm

theorem cons :
    m.Witness (unit.tensor m) (λ_ _).inv (λ_ _).inv (fun i => ((), i)) where
  push w := ⟨trivial, w⟩
  full {_ j} w := ⟨j.2, w.2, rfl⟩
  square xi yj := (leftUnitor_inv_naturality (m.entry xi yj)).symm

end EntryTest

end

end OAI.RepresentationTheory.Graded
