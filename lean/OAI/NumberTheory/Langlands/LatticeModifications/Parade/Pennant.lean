module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Token
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max

/-!
# Fresh labels and onward arraying

A row label includes the slot, so a face *at slot j* uses columns
(j,0), (j,1), ... . We generally book **fresh** labels when desired;
one can exhibit any finite array. And can splice, keeping or
extending labels when suitable.
-/

public section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Parade
open Supply

variable {X : Type} {P : X → Prop} {j : ℕ}
  {f g v : Face} {a b t : Col → X}

/-- One-slot palette. -/
structure Arrayed (P : X → Prop) (j : ℕ) (f : Face) (a : Col → X) : Prop where
  slots : f.slots = {j}
  column i : i ∈ f → P (a i)

structure Keeps (f : Face) (a : Col → X) (g : Face) (b : Col → X) : Prop where
  subset : f ⊆ g
  agree i : i ∈ f → a i = b i

theorem Arrayed.nonempty (h : Arrayed P j f a) : f.Nonempty :=
  Finset.image_nonempty.mp (show f.slots.Nonempty by rw [h.slots]; simp)

theorem Arrayed.index (h : Arrayed P j f a) {i} (hi : i ∈ f) :
    i.1 = j := by
  have : i.1 ∈ f.slots := Finset.mem_image_of_mem _ hi
  simpa [h.slots] using this

theorem Keeps.trans (h : Keeps f a g b) (e : Keeps g b v t) :
    Keeps f a v t :=
  ⟨h.subset.trans e.subset, fun i hi => (h.agree i hi).trans (e.agree i (h.subset hi))⟩


theorem Arrayed.splice (h : Arrayed P j f a) (e : Arrayed P j g b)
    (same : ∀ i ∈ f, i ∈ g → a i = b i) :
    ∃ t, Arrayed P j (f ∪ g) t ∧ Keeps f a (f ∪ g) t ∧ Keeps g b (f ∪ g) t := by
  let t i := if i ∈ f then a i else b i
  refine ⟨t, ⟨?_, ?_⟩, ⟨Finset.subset_union_left, fun i hi => (ite_eq_left hi).symm⟩,
    ⟨Finset.subset_union_right, ?_⟩⟩
  · rw [Face.slots,Finset.image_union]
    change f.slots ∪ g.slots = _
    rw [h.slots,e.slots,Finset.union_idempotent]
  · intro i hi
    unfold t
    split
    · exact h.column _ ‹_›
    · exact e.column _ ((Finset.mem_union.mp hi).resolve_left ‹_›)
  · intro i hi
    unfold t
    split
    · exact (same i ‹_› hi).symm
    · rfl

theorem Arrayed.map (h : Arrayed P j f a) {Y : Type} (k : X → Y)
    {Q : Y → Prop} (g : ∀ x, P x → Q (k x)) :
    Arrayed Q j f (k ∘ a) :=
  ⟨h.slots, fun i hi => g _ (h.column i hi)⟩


theorem flags {I : Type} [Finite I] [Nonempty I] (p : I → X) (hp : ∀ i, P (p i))
    (j : ℕ) (avoid : Face) :
    ∃ f a, Arrayed P j f a ∧ Disjoint f avoid ∧ ∃ e : I ≃ f, ∀ i, a (e i) = p i := by
  let := Fintype.ofFinite I
  obtain ⟨o⟩ := (inferInstance : Nonempty I)
  let high := avoid.sup Prod.snd
  let e₀ := Fintype.equivFin I
  let k i : Col := (j, high + (e₀ i).val + 1)
  let f := Finset.univ.image k
  have mem i : k i ∈ f := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have cover (c) (hc : c ∈ f) : ∃ i, k i = c :=
    (Finset.mem_image.mp hc).imp fun _ => And.right
  let e : I ≃ f := Equiv.ofBijective (fun i => ⟨k i, mem i⟩) (by
    constructor
    · intro i i' eq
      have : high + (e₀ i).val + 1 = high + (e₀ i').val + 1 :=
        congrArg (fun s : f => s.val.2) eq
      exact e₀.injective <| Fin.ext (by omega)
    · exact fun s => (cover _ s.property).imp fun _ => Subtype.ext)
  let d (i : Col) := if h : i ∈ f then e.symm ⟨i,h⟩ else o
  refine ⟨f, fun i => p (d i), ⟨?_, fun _ _ => hp _⟩, ?_, e, ?_⟩

  · refine Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr ?_)
    · intro c hc
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨_,rfl⟩ := cover i hi
      exact Finset.mem_singleton.mpr rfl
    · exact Finset.mem_image_of_mem Prod.fst (mem o)
  · apply Finset.disjoint_left.mpr
    intro c hc cm
    obtain ⟨i,rfl⟩ := cover c hc
    have : high + (e₀ i).val + 1 ≤ high := Finset.le_sup (f := Prod.snd) cm
    omega
  · intro i
    apply congrArg p
    simp [d, (e i).property]


theorem Arrayed.encases {I : Type} [Finite I] (h : Arrayed P j f a)
    (p : I → X) (hp : ∀ i, P (p i)) (avoid : Face) :
    ∃ g b, Arrayed P j g b ∧ Keeps f a g b ∧
      Disjoint (g \ f) avoid ∧ ∀ i, ∃ c ∈ g, b c = p i := by
  by_cases hn : Nonempty I
  · obtain ⟨g, b, arr, dj, e, eq⟩ := flags p hp j (f ∪ avoid)
    obtain ⟨t, good, l, r⟩ := h.splice arr fun c hf hg =>
      (Finset.disjoint_left.mp dj hg (Finset.mem_union_left _ hf)).elim
    refine ⟨_, _, good, l, Finset.disjoint_left.mpr ?_, fun i =>
      ⟨_, r.subset (e i).property, (r.agree _ (e i).property).symm.trans (eq i)⟩⟩
    intro c hc cm
    obtain ⟨hu, nf⟩ := Finset.mem_sdiff.mp hc
    exact Finset.disjoint_left.mp dj ((Finset.mem_union.mp hu).resolve_left nf)
      (Finset.mem_union_right _ cm)
  · exact ⟨f, a, h, ⟨fun _ i => i, fun _ _ => rfl⟩, by simp, fun i => (hn ⟨i⟩).elim⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Parade
