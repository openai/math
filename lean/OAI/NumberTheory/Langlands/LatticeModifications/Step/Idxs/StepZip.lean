module

public import OAI.NumberTheory.Langlands.LatticeModifications.Step.StepIndex
public import Mathlib.Algebra.BigOperators.Fin

/-! # Combining data along a word with index

See also `StepIndex`. A fixed chain indexed by `a : Idxs A` can be viewed as a list of
pairs `(s,i)`, a step together with an index in that step. In particular we can multiply
quantities defined for such pairs, compatibly with concatenation, duality and renaming.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Step.Idxs

variable {n : ℕ} {E E' : Type} {A B : List (Step n E)} {R S : Type*}

section unary

/-- Apply a function on indexed steps along the word with index `a`. -/
def foldList (f : (s : Step n E) → s.Idx → R) (a : Idxs A) : List R :=
  List.ofFn fun j => f _ (a j)

/-- Decorate a word with an index. -/
def decorated (a : Idxs A) : List ((s : Step n E) × s.Idx) :=
  foldList Sigma.mk a

variable (f : (s : Step n E) → s.Idx → R) (g : (s : Step n E') → s.Idx → R)

@[simp]
lemma length_foldList (a : Idxs A) : (foldList f a).length = A.length := List.length_ofFn

lemma map_foldList (a : Idxs A) (g : R → S) :
    (foldList f a).map g = foldList (fun s i => g (f s i)) a := List.map_ofFn

@[simp]
lemma decorated_fst (a : Idxs A) : (decorated a).map Sigma.fst = A := by
  rw [decorated, map_foldList]
  exact List.ofFn_get _

@[simp]
lemma decorated_snd (a : Idxs A) :
    (decorated a).map (fun x => x.2.1) = coords a :=
  map_foldList _ _ _

lemma decorated_ext {l m : List ((s : Step n E) × s.Idx)}
    (h : l.map Sigma.fst = m.map Sigma.fst)
    (k : l.map (fun x => x.2.1) = m.map (fun x => x.2.1)) : l = m := by
  induction l generalizing m with
  | nil => cases m <;> simp_all
  | cons x l ih =>
    rcases x with ⟨s, i⟩
    rcases m with _ | ⟨⟨s', i'⟩, m⟩
    · simp at h
    simp at h k
    obtain ⟨rfl, h⟩ := h
    have := Subtype.ext k.1
    rw [this, ih h k.2]

lemma foldList_decorated (a : Idxs A) :
    foldList f a = (decorated a).map (fun x => f x.1 x.2) :=
  (map_foldList Sigma.mk a (fun x => f x.1 x.2)).symm

@[simp]
lemma foldList_join (ab : Idxs A × Idxs B) :
    foldList f (join A B ab) = foldList f ab.1 ++ foldList f ab.2 := by
  have h : decorated (join A B ab) = decorated ab.1 ++ decorated ab.2 :=
    decorated_ext (by simp) (by simp)
  simp [foldList_decorated, h]

@[simp]
lemma foldList_dual (a : Idxs A) :
    foldList f (dual A a) = (foldList (fun s i => f s.rev i) a).reverse := by
  have h : decorated (dual A a) =
      (decorated a).reverse.map (fun x => ⟨x.1.rev, x.2⟩) := by
    apply decorated_ext
    · rw [decorated_fst, List.map_map]
      change Step.dual A = (decorated a).reverse.map (rev ∘ Sigma.fst)
      rw [← List.map_map, List.map_reverse, decorated_fst]
      rfl
    · simp [Function.comp_def]
  simp [foldList_decorated, h, Function.comp_def]

@[simp]
lemma foldList_rename (e : E → E') (a : Idxs A) :
    foldList g (rename e A a) = foldList (fun s i => g (s.map e) i) a := by
  have h : decorated (rename e A a) =
      (decorated a).map (fun x => ⟨x.1.map e, x.2⟩) := by
    apply decorated_ext
    · rw [decorated_fst, List.map_map]
      change A.map (map e) = (decorated a).map (map e ∘ Sigma.fst)
      rw [← List.map_map, decorated_fst]
    · simp [Function.comp_def]
  simp [foldList_decorated, h, Function.comp_def]

@[simp]
lemma foldList_singleton (s : Step n E) (i : s.Idx) :
    foldList f (singleton s i) = [f s i] := rfl

variable [CommMonoid R]

@[to_additive]
lemma prod_foldList (a : Idxs A) :
    (foldList f a).prod = ∏ j, f _ (a j) :=
  List.prod_ofFn

@[to_additive]
lemma prod_join (ab : Idxs A × Idxs B) :
    ∏ j, f _ (join A B ab j) = (∏ j, f _ (ab.1 j)) * ∏ j, f _ (ab.2 j) := by
  simp only [← prod_foldList, foldList_join, List.prod_append]

@[to_additive]
lemma prod_dual (a : Idxs A) :
    ∏ j, f _ (dual A a j) = ∏ j, f (A.get j).rev (a j) := by
  rw [← prod_foldList, foldList_dual, List.prod_reverse, prod_foldList]

@[to_additive]
lemma prod_rename (e : E → E') (a : Idxs A) :
    ∏ j, g _ (rename e A a j) = ∏ j, g ((A.get j).map e) (a j) := by
  rw [← prod_foldList, foldList_rename, prod_foldList]

@[to_additive]
lemma prod_singleton (s : Step n E) (i : s.Idx) :
    ∏ j, f _ (singleton s i j) = f s i := by
  rw [← prod_foldList, foldList_singleton, List.prod_cons, List.prod_nil, mul_one]

end unary

section binary

variable (f : (s : Step n E) → s.Idx → s.Idx → R)
variable (g : (s : Step n E') → s.Idx → s.Idx → R)

/-- Apply a function on doubly indexed steps along the word. -/
def foldList₂ (a b : Idxs A) : List R :=
  List.ofFn fun j => f _ (a j) (b j)

private lemma foldList₂_zip (a b : Idxs A) :
    foldList₂ f a b = List.zipWith (· <| ·)
      (foldList (fun s i I => f s i (if h : I.card = s.rank then ⟨I, h⟩ else i)) a)
      (coords b) := by
  apply List.ext_getElem
  · simp [foldList₂]
  intro i hi hi'
  have hij : i < A.length := by simpa [foldList₂] using hi
  simp [foldList₂, List.getElem_zipWith, getElem_coords, foldList, (b ⟨i, hij⟩).2]

@[simp]
lemma foldList₂_join (ab cd : Idxs A × Idxs B) :
    foldList₂ f (join A B ab) (join A B cd) =
      foldList₂ f ab.1 cd.1 ++ foldList₂ f ab.2 cd.2 := by
  rw [foldList₂_zip, foldList₂_zip, foldList₂_zip, foldList_join, coords_join,
    List.zipWith_append (by simp)]

@[simp]
lemma foldList₂_dual (a b : Idxs A) :
    foldList₂ f (dual A a) (dual A b) =
      (foldList₂ (fun s i j => f s.rev i j) a b).reverse := by
  rw [foldList₂_zip, foldList₂_zip, foldList_dual, coords_dual, List.reverse_zipWith (by simp)]
  rfl

@[simp]
lemma foldList₂_rename (e : E → E') (a b : Idxs A) :
    foldList₂ g (rename e A a) (rename e A b) =
      foldList₂ (fun s i j => g (s.map e) i j) a b := by
  rw [foldList₂_zip, foldList₂_zip, foldList_rename, coords_rename]
  rfl

@[simp]
lemma foldList₂_singleton (s : Step n E) (i j : s.Idx) :
    foldList₂ f (singleton s i) (singleton s j) = [f s i j] := rfl

variable [CommMonoid R]

@[to_additive]
lemma prod_foldList₂ (a b : Idxs A) :
    (foldList₂ f a b).prod = ∏ j, f _ (a j) (b j) :=
  List.prod_ofFn

@[to_additive sum₂_join]
lemma prod₂_join (ab cd : Idxs A × Idxs B) :
    ∏ j, f _ (join A B ab j) (join A B cd j) =
      (∏ j, f _ (ab.1 j) (cd.1 j)) * ∏ j, f _ (ab.2 j) (cd.2 j) := by
  simp only [← prod_foldList₂, foldList₂_join, List.prod_append]

@[to_additive sum₂_dual]
lemma prod₂_dual (a b : Idxs A) :
    ∏ j, f _ (dual A a j) (dual A b j) = ∏ j, f (A.get j).rev (a j) (b j) := by
  rw [← prod_foldList₂, foldList₂_dual, List.prod_reverse, prod_foldList₂]

@[to_additive sum₂_rename]
lemma prod₂_rename (e : E → E') (a b : Idxs A) :
    ∏ j, g _ (rename e A a j) (rename e A b j) =
      ∏ j, g ((A.get j).map e) (a j) (b j) := by
  rw [← prod_foldList₂, foldList₂_rename, prod_foldList₂]

@[to_additive sum₂_singleton]
lemma prod₂_singleton (s : Step n E) (i j : s.Idx) :
    ∏ k, f _ (singleton s i k) (singleton s j k) = f s i j := by
  rw [← prod_foldList₂, foldList₂_singleton, List.prod_cons, List.prod_nil, mul_one]

end binary

end OAI.NumberTheory.Langlands.LatticeModifications.Step.Idxs
