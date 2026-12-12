module

public import Mathlib.Topology.ContinuousMap.Basic

/-!
# Shells for cusp marking

In §M (paper 1) we use a special cohomology class built from a
cover arranged like the boundary of a simplex. Here is just the
topological cover data, before cohomology.

A `Shell r X` will give an integral degree-r class relative to its
zeroth face. Faces are closed, forming a cover with forbidden full
intersection. Splitting off the last face, we obtain a smaller shell
on the overlap with the union of the other faces.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

@[ext] structure Shell (r : ℕ) (X : Type) [TopologicalSpace X] where
  face : Fin (r+2) → Set X
  closed (i) : IsClosed (face i)
  cover (x) : ∃ i, x ∈ face i
  separated (x) : ∃ i, x ∉ face i

namespace Shell
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {r : ℕ} (S : Shell r X)

/-- Union of all but the last face. -/
def front : Set X := ⋃ i : Fin (r+1), S.face i.castSucc

abbrev last : Set X := S.face (Fin.last _)

def seam : Set X := S.last ∩ S.front

theorem closed_front : IsClosed S.front :=
  isClosed_iUnion_of_finite fun _ => S.closed _

theorem closed_seam : IsClosed S.seam :=
  (S.closed _).inter S.closed_front

theorem zero_subset_front : S.face 0 ⊆ S.front :=
  fun _ h => Set.mem_iUnion.mpr ⟨0, h⟩

theorem union : S.front ∪ S.last = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨i, hi⟩ := S.cover x
  induction i using Fin.lastCases with
  | last => exact Or.inr hi
  | cast k => exact Or.inl (Set.mem_iUnion.mpr ⟨k, hi⟩)

theorem seam_empty (S : Shell 0 X) : S.seam = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx, h⟩
  obtain ⟨i, hi⟩ := S.separated x
  induction i using Fin.lastCases with
  | last => exact hi hx
  | cast k =>
    obtain ⟨i, h⟩ := Set.mem_iUnion.mp h
    have : i = k := by ext; omega
    subst i
    exact hi h

instance (S : Shell 0 X) : IsEmpty S.seam :=
  by rw [S.seam_empty]; infer_instance

def smaller (S : Shell (r+1) X) : Shell r S.seam where
  face i := Subtype.val ⁻¹' S.face i.castSucc
  closed _ := (S.closed _).preimage continuous_subtype_val
  cover x := by have h := Set.mem_iUnion.mp x.prop.2; exact h
  separated x := by
    obtain ⟨i, hi⟩ := S.separated x
    induction i using Fin.lastCases with
    | last => exact False.elim (hi x.prop.1)
    | cast k => exact ⟨k, hi⟩

lemma smaller_face (S : Shell (r+1) X) (i) :
    S.smaller.face i = Subtype.val ⁻¹' S.face i.castSucc := rfl

def pull (f : C(Y, X)) : Shell r Y where
  face i := f ⁻¹' S.face i
  closed i := (S.closed i).preimage f.continuous
  cover x := S.cover (f x)
  separated x := S.separated (f x)

lemma pull_face (f : C(Y, X)) (i) : (S.pull f).face i = f ⁻¹' S.face i := rfl

lemma pull_front (f : C(Y, X)) : (S.pull f).front = f ⁻¹' S.front := by
  simp [front, Set.preimage_iUnion, pull_face]

lemma pull_seam (f : C(Y, X)) : (S.pull f).seam = f ⁻¹' S.seam := by
  rw [seam, pull_front]
  rfl

lemma pull_id : S.pull (.id _) = S := rfl

lemma pull_comp (f : C(Y, X)) (g : C(Z, Y)) :
    S.pull (f.comp g) = (S.pull f).pull g := rfl

def Maps (T : Shell r Y) (f : X → Y) : Prop :=
  ∀ i, Set.MapsTo f (S.face i) (T.face i)

lemma maps_pull (f : C(Y, X)) : (S.pull f).Maps S f := fun _ _ h => h

lemma maps_id : S.Maps S id := fun _ _ h => h

variable {S} {T : Shell r Y} {f : X → Y}

lemma Maps.comp {U : Shell r Z} {g : Y → Z} (hg : T.Maps U g) (hf : S.Maps T f) :
    S.Maps U (g ∘ f) := fun i => (hg i).comp (hf i)

lemma Maps.front (h : S.Maps T f) : Set.MapsTo f S.front T.front := by
  intro x hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨i, h _ hi⟩

lemma Maps.seam (h : S.Maps T f) : Set.MapsTo f S.seam T.seam :=
  fun _ hx => ⟨h _ hx.1, h.front hx.2⟩

lemma Maps.smaller {S : Shell (r+1) X} {T : Shell (r+1) Y} (h : S.Maps T f) :
    S.smaller.Maps T.smaller (fun x => ⟨f x, h.seam x.prop⟩) :=
  fun _ _ hx => h _ hx

end Shell
end OAI.NumberTheory.Transcendence.MumfordTate.M
