module

public import Mathlib.Data.List.OfFn
public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsStep

/-!
# Fixed-point/tensor indices for words of lattice steps

The indices are dependent tuples (`Step.Idxs`). We also provide an injective list
projection `Idxs.coords`, which can be useful e.g. across different parenthesizations
of concatenation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Step

variable {n : ℕ} {Emb Emb' : Type}

/-- Dual word (reverse the order and flip directions). -/
def dual (A : List (Step n Emb)) : List (Step n Emb) :=
  A.reverse.map rev

@[simp] lemma dual_dual (A : List (Step n Emb)) : dual (dual A) = A := by
  simp [dual, Function.comp_def]

@[simp] lemma dual_append (A B : List (Step n Emb)) : dual (A ++ B) = dual B ++ dual A := by
  simp [dual]

@[simp] lemma dual_nil : dual ([] : List (Step n Emb)) = [] := rfl
@[simp] lemma dual_singleton (s : Step n Emb) : dual [s] = [s.rev] := rfl
@[simp] lemma length_dual (A : List (Step n Emb)) : (dual A).length = A.length := by simp [dual]

lemma dual_ranks (A : List (Step n Emb)) :
    (dual A).map rank = (A.map rank).reverse := by
  simp [dual, Function.comp_def]

namespace Idxs

variable {A B : List (Step n Emb)}

/-- List of coordinate subsets. -/
def coords (a : Idxs A) : List (Finset (Fin n)) :=
  List.ofFn fun i => (a i).1

@[simp] lemma length_coords (a : Idxs A) : (coords a).length = A.length := List.length_ofFn

lemma coords_injective : Function.Injective (coords (A := A)) := by
  intro a b h
  funext i
  exact Subtype.ext (congrFun (List.ofFn_inj.mp h) i)

lemma getElem_coords (a : Idxs A) {i : ℕ} (h : i < (coords a).length) :
    (coords a)[i] = (a ⟨i, by simpa using h⟩).1 := List.getElem_ofFn _

lemma coords_ranks (a : Idxs A) : (coords a).map Finset.card = A.map rank := by
  apply List.ext_getElem (by simp)
  intro i h k
  rw [List.getElem_map, getElem_coords, List.getElem_map]
  exact (a _).2

/-- Index for a compatible list of coordinate subsets. -/
def ofCoords (A : List (Step n Emb)) (l : List (Finset (Fin n)))
    (h : l.map Finset.card = A.map rank) : Idxs A :=
  fun i =>
    have hi : i.val < (A.map rank).length := by simp
    have hi' : i.val < (l.map Finset.card).length := h ▸ hi
    have hij : i.val < l.length := by simpa using hi'
    ⟨l[i.val], by
      have e : (l.map Finset.card)[i.val] = (A.map rank)[i.val] :=
        List.getElem_of_eq h _
      rw [List.getElem_map, List.getElem_map] at e
      exact e⟩

@[simp] lemma coords_ofCoords (l : List (Finset (Fin n))) (h : l.map Finset.card = A.map rank) :
    coords (ofCoords A l h) = l := by
  apply List.ext_getElem
  · simpa using congrArg List.length h.symm
  · intro i h k
    rw [getElem_coords]
    rfl

/-- Empty index. -/
def empty : Idxs ([] : List (Step n Emb)) := fun i => Fin.elim0 i

lemma eq_empty (a : Idxs ([] : List (Step n Emb))) : a = empty := by
  funext i
  exact Fin.elim0 i

@[simp] lemma coords_nil (a : Idxs ([] : List (Step n Emb))) : coords a = [] := rfl

/-- Indexing the one-step word. -/
def singleton (s : Step n Emb) : s.Idx ≃ Idxs [s] where
  toFun i := ofCoords [s] [i.1] (by simp [i.2])
  invFun a := a ⟨0, by simp⟩
  left_inv _ := rfl
  right_inv a := by
    funext i
    obtain ⟨_ | _, h⟩ := i
    · rfl
    · simp at h

@[simp] lemma coords_singleton (s : Step n Emb) (i : s.Idx) :
    coords (singleton s i) = [i.1] := by simp [singleton]

/-- Reindex along a change of labels (or dimensions-preserving operation). -/
def relabel {C : List (Step n Emb')} (h : A.map rank = C.map rank) :
    Idxs A ≃ Idxs C where
  toFun a := ofCoords C (coords a) ((coords_ranks _).trans h)
  invFun c := ofCoords A (coords c) ((coords_ranks _).trans h.symm)
  left_inv _ := coords_injective (by simp)
  right_inv _ := coords_injective (by simp)

@[simp] lemma coords_relabel {C : List (Step n Emb')} (h : A.map rank = C.map rank) (a : Idxs A) :
    coords (relabel h a) = coords a := by simp [relabel]

/-- Reindex along word equality. -/
def cast (h : A = B) : Idxs A ≃ Idxs B := h ▸ Equiv.refl _

@[simp] lemma coords_cast (h : A = B) (a : Idxs A) : coords (cast h a) = coords a := by
  cases h
  rfl

/-- Rename the factor indices. -/
def rename (f : Emb → Emb') (A : List (Step n Emb)) :
    Idxs A ≃ Idxs (A.map (map f)) :=
  relabel (by rw [List.map_map]; rfl)

@[simp] lemma coords_rename (f : Emb → Emb') (a : Idxs A) :
    coords (rename f A a) = coords a := coords_relabel _ _

/-- Index the dual word. -/
def dual (A : List (Step n Emb)) : Idxs A ≃ Idxs (Step.dual A) where
  toFun a := ofCoords _ (coords a).reverse (by rw [List.map_reverse, coords_ranks, dual_ranks])
  invFun a := ofCoords _ (coords a).reverse (by
    rw [List.map_reverse, coords_ranks, dual_ranks, List.reverse_reverse])
  left_inv _ := coords_injective (by simp)
  right_inv _ := coords_injective (by simp)

@[simp] lemma coords_dual (a : Idxs A) : coords (dual A a) = (coords a).reverse := by
  simp [dual]

/-- Pairing two indices. -/
def pair (ab : Idxs A × Idxs B) : Idxs (A ++ B) :=
  ofCoords _ (coords ab.1 ++ coords ab.2) (by simp [coords_ranks])

lemma pair_coords (ab : Idxs A × Idxs B) :
    coords (pair ab) = coords ab.1 ++ coords ab.2 := coords_ofCoords _ _

/-- Concatenation of indices. -/
def join (A B : List (Step n Emb)) :
    Idxs A × Idxs B ≃ Idxs (A ++ B) :=
  Equiv.ofBijective pair (by
    constructor
    · intro a b h
      have h := congrArg coords h
      rw [pair_coords, pair_coords] at h
      obtain ⟨l, r⟩ := List.append_inj h (by simp)
      exact Prod.ext (coords_injective l) (coords_injective r)
    · intro a
      have h := coords_ranks a
      rw [List.map_append] at h
      obtain ⟨x, y, e, hx, hy⟩ := List.map_eq_append_iff.mp h
      refine ⟨(ofCoords A x hx, ofCoords B y hy), coords_injective ?_⟩
      rw [pair_coords, e]
      simp)

@[simp] lemma coords_join (ab : Idxs A × Idxs B) :
    coords (join A B ab) = coords ab.1 ++ coords ab.2 := pair_coords _

lemma join_left (ab : Idxs A × Idxs B) (i : Fin A.length) :
    (join A B ab ⟨i.val, by simp; omega⟩).1 = (ab.1 i).1 := by
  have h := (getElem_coords (join A B ab) (i := i.val) (by simp; omega)).symm
  simp only [coords_join] at h
  rw [List.getElem_append_left (by simp), getElem_coords] at h
  exact h

lemma join_right (ab : Idxs A × Idxs B) (i : Fin B.length) :
    (join A B ab ⟨A.length + i.val, by simp⟩).1 = (ab.2 i).1 := by
  have h := (getElem_coords (join A B ab) (i := A.length + i.val) (by simp)).symm
  simp only [coords_join] at h
  rw [List.getElem_append_right (by simp)] at h
  simpa [getElem_coords] using h

end Idxs

end OAI.NumberTheory.Langlands.LatticeModifications.Step
