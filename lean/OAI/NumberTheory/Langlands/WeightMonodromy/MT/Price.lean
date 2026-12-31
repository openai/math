module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Model

/-!
# Prices over the ideal meter

Paper 7 (`tests-measurements`). We use literal predicates on models as
contexts. `UsesCtx S C` ensures C can be expressed by a finite set
of readings on values supported by the allocation `S` of leaves.
This file defines the price of such a predicate as a real number
(no extended values) and describes the relationship with the
finite-register meter at finite height.

**Simplification** vs MT. Use *flat* shutters for rear readings, at
a common height for all variables and fragments. Fragment into
just two pieces by a single cut, with complementary transparency
demands. This gives exact price rules at finite heights, and the
normalized price above rear baselines can only decrease as height
increases. We take the inf in an asymmetric form: allow any test
list stronger than the predicate. The converse upper approximation
theorem, for a test list implied by the predicate, uses compactness.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN

variable {G : Geo finiteKit} {B : Bank}

abbrev Ctx (B : Bank) := Model B → Prop

/-- Semantics of a conjunction. -/
def allTests (B : Bank) (Q : Set (Test B.geo)) : Ctx B :=
  fun m => ∀ t ∈ Q, m.Has t

/-- Finite set of tests supported in s. -/
structure Supported (s : Set Slot) (Q : Set (Test G)) : Prop where
  finite : Q.Finite
  reads : ∀ t ∈ Q, ReadsOnly s t.f


lemma Supported.mono {s s' : Set Slot} {Q : Set (Test G)}
    (h : Supported s Q) (hs : s ⊆ s') : Supported s' Q :=
  ⟨h.finite, fun t ht => (h.reads t ht).extend hs⟩

/-- C can be expressed by a finite conjunction on S. -/
def UsesCtx (S : Set ℕ) (C : Ctx B) : Prop :=
  ∃ Q, Supported (used S) Q ∧ C = allTests B Q

namespace UsesCtx

variable {S S' : Set ℕ} {C D : Ctx B}

lemma mono (h : UsesCtx S C) (hs : S ⊆ S') : UsesCtx S' C := by
  obtain ⟨_, h, rfl⟩ := h
  exact ⟨_, h.mono (used_mono hs), rfl⟩

lemma globalize (h : UsesCtx S C) : UsesCtx Set.univ C :=
  h.mono (Set.subset_univ _)

lemma congr (h : UsesCtx S C) (he : ∀ m, C m ↔ D m) : UsesCtx S D :=
  (funext fun m => propext (he m) : C = D) ▸ h

lemma top : UsesCtx S (fun _ : Model B => True) :=
  ⟨∅, ⟨Set.finite_empty, by simp⟩, by funext m; simp [allTests]⟩

lemma read {A : AL} {r : Em B.geo A} {f : Ω → A}
    (hf : Uses S f) : UsesCtx S (fun m : Model B => m.Read r f) := by
  refine ⟨{test r f}, ⟨Set.finite_singleton _, ?_⟩, ?_⟩
  · rintro t (rfl : t = _)
    exact hf
  · funext m
    simp only [allTests, Set.mem_singleton_iff, forall_eq]; rfl


lemma and (h : UsesCtx S C) (h' : UsesCtx S D) :
    UsesCtx S (fun m => C m ∧ D m) := by
  obtain ⟨Q, h, rfl⟩ := h
  obtain ⟨R, h', rfl⟩ := h'
  exact ⟨Q ∪ R, ⟨h.finite.union h'.finite,
      fun t ht => ht.elim (h.reads t) (h'.reads t)⟩,
    by funext m; simp [allTests, or_imp, forall_and]⟩

lemma forall_mem {ι : Type*} {I : Set ι} (hi : I.Finite) {F : ι → Ctx B}
    (h : ∀ i ∈ I, UsesCtx S (F i)) :
    UsesCtx S (fun m => ∀ i ∈ I, F i m) := by
  induction I, hi using Set.Finite.induction_on with
  | empty => simpa using (top (B := B) (S := S))
  | @insert i I _ _ ih =>
    rw [Set.forall_mem_insert] at h
    exact (h.1.and (ih h.2)).congr fun m => (Set.forall_mem_insert (P := fun i => F i m)).symm

lemma all {ι : Type*} [Finite ι] {F : ι → Ctx B}
    (h : ∀ i, UsesCtx S (F i)) :
    UsesCtx S (fun m => ∀ i, F i m) := by
  simpa using forall_mem (F := F) (Set.finite_univ) (fun i _ => h i)

end UsesCtx

/-- For decoupling: all S values are hot. -/
def Model.HotOn (m : Model B) (S : Set ℕ) : Prop :=
  ∀ ⦃X : Type⦄ {f : Ω → X}, Uses S f → m.Hot f


/-- Immediate parents. -/
def Paid.parents {A : AL} : Paid A → Set Item
  | .leaf .. => ∅
  | .frag _ _ ps .. => Set.range (fun i => ⟨_,ps i⟩)

/-- A finite closed set of paid variables. -/
@[ext]
structure Board where
  items : Set Item
  finite : items.Finite
  closed : ∀ p ∈ items, p.2.parents ⊆ items

def Board.slots (b : Board) : Set Slot := Item.slot '' b.items

/-- A bijective labeling of an assignment. -/
structure Tape (s : Set Slot) where
  A : AL
  draw : A → Ω
  bij : Function.Bijective (fun a (i : s) => draw a i.val)

/-- Rear requirements. -/
def rear (B : Bank) (b : Board) (h : ℝ) : Set (Test B.geo) :=
  {t | ∃ p ∈ b.items, t ∈ p.2.rear B h}

/-- Realizes a list of readings. -/
def Actual {X : L} (x : State G X) (draw : X → Ω) (Q : Set (Test G)) : Prop :=
  ∀ t ∈ Q, Sees t.r x (t.f ∘ draw)

/-- Baseline capacity. -/
def base (B : Bank) (b : Board) (h δ : ℝ) : ℝ :=
  ∑ p ∈ b.finite.toFinset, ((p.2.rear B h).map (fun t => cap δ t.r)).sum

/-- Candidate satisfying the rear requirements. -/
structure Ready (B : Bank) (b : Board) (h : ℝ) {X : L}
    (x : State B.geo X) (draw : X → Ω) : Prop where
  nonneg : 0 ≤ h
  low : LowAll x 0
  actual : Actual x draw (rear B b h)


def pays (δ : ℝ) (C : Ctx B) : Set ℝ :=
  {r | ∃ (b : Board) (T : Tape b.slots) (Q : Set (Test B.geo)),
    Supported b.slots Q ∧ allTests B Q ≤ C ∧
    ∃ (h : ℝ) (x : State B.geo T.A.lab),
      Ready B b h x T.draw ∧ Actual x T.draw Q ∧
      r = cost δ x - base B b h δ}

/-- Ideal price (use with `UsesCtx` and `0 ≤ δ`). -/
def price (δ : ℝ) (C : Ctx B) : ℝ :=
  sInf (pays δ C)

end OAI.NumberTheory.Langlands.WeightMonodromy.MT
