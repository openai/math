module

public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Data.Set.Finite.Basic

/-!
# Working with finite images

Elementary helpers for reasoning about families (of points, places,
automorphisms) that needn't be finite but only have finitely many distinct
restrictions to a given finite stage.
-/

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Fiber

variable {α β γ : Type*} {s : Set α} {f : α → β}

/-- Choose finitely many representatives, one per image, allowing us
to specify some preferred choices. -/
theorem samples_extending (h : (f '' s).Finite)
    {p : Set α} (hp : p ⊆ s) (hinj : p.InjOn f) :
    ∃ t : Finset α, (∀ ⦃a⦄, a ∈ t → a ∈ s) ∧
      (∀ ⦃a⦄, a ∈ s → ∃ b ∈ t, f a = f b) ∧
      (∀ ⦃a⦄, a ∈ t → ∀ ⦃b⦄, b ∈ t → f a = f b → a = b) ∧
      (∀ ⦃a⦄, a ∈ p → a ∈ t) := by
  have (y : β) (hy : y ∈ f '' s) : ∃ a ∈ s, f a = y ∧ (y ∈ f '' p → a ∈ p) := by
    by_cases hp' : y ∈ f '' p
    · obtain ⟨a, ha, rfl⟩ := hp'
      exact ⟨a, hp ha, rfl, fun _ => ha⟩
    · obtain ⟨a, ha, rfl⟩ := hy
      exact ⟨a, ha, rfl, fun e => (hp' e).elim⟩
  choose g hg e hp' using fun y : f '' s => this y y.property
  have := h.fintype
  refine ⟨(Set.finite_range g).toFinset, ?_⟩
  simp only [Set.Finite.mem_toFinset]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact hg y
  · intro a ha
    let y : f '' s := ⟨f a, ⟨a, ha, rfl⟩⟩
    exact ⟨g y, ⟨y, rfl⟩, (e y).symm⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ he
    rw [e, e] at he
    exact congrArg g (Subtype.ext he)
  · intro a ha
    let y : f '' s := ⟨f a, ⟨a, hp ha, rfl⟩⟩
    exact ⟨y, hinj (hp' y ⟨a, ha, rfl⟩) ha (e y)⟩

theorem samples (h : (f '' s).Finite) :
    ∃ t : Finset α, (∀ ⦃a⦄, a ∈ t → a ∈ s) ∧
      (∀ ⦃a⦄, a ∈ s → ∃ b ∈ t, f a = f b) ∧
      (∀ ⦃a⦄, a ∈ t → ∀ ⦃b⦄, b ∈ t → f a = f b → a = b) := by
  obtain ⟨t, mem, get, inj, _⟩ := samples_extending h (Set.empty_subset _) (by simp)
  exact ⟨t, mem, get, inj⟩

theorem samples_with (h : (f '' s).Finite) {a : α} (ha : a ∈ s) :
    ∃ t : Finset α, a ∈ t ∧ (∀ ⦃a⦄, a ∈ t → a ∈ s) ∧
      (∀ ⦃a⦄, a ∈ s → ∃ b ∈ t, f a = f b) ∧
      (∀ ⦃a⦄, a ∈ t → ∀ ⦃b⦄, b ∈ t → f a = f b → a = b) := by
  obtain ⟨t, mem, get, inj, inc⟩ :=
    samples_extending h (Set.singleton_subset_iff.mpr ha) (Set.injOn_singleton _ _)
  exact ⟨t, inc rfl, mem, get, inj⟩

/-- Transfer finiteness of the image along a factorization. -/
lemma finite_via (h : (f '' s).Finite)
    {g : α → γ} (hg : ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → f a = f b → g a = g b) :
    (g '' s).Finite := by
  obtain ⟨t, mem, get, _⟩ := samples h
  apply (t.finite_toSet.image g).subset
  rintro _ ⟨a, ha, rfl⟩
  obtain ⟨b, hb, eq⟩ := get ha
  exact ⟨b, hb, (hg ha (mem hb) eq).symm⟩

end OAI.NumberTheory.RankCircuits.XL.Fiber
