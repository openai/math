module

public import OAI.NumberTheory.Langlands.Tensor.Format.Local
public import Mathlib.Algebra.BigOperators.Finprod

/-! # Scores through products and direct sums -/

public section

namespace OAI.NumberTheory.Langlands.Tensor.Format.LocalSum

variable {X α ι : Type} {A : Format X α}

theorem sum {s : Finset ι} {σ : ι → α → ℝ}
    (h : ∀ i ∈ s, A.LocalSum (σ i)) :
    A.LocalSum (fun j => ∑ i ∈ s, σ i j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (A := A) 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add (h i (Finset.mem_insert_self ..)) (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

theorem pi [Finite ι] {α : ι → Type} {A : ∀ i, Format X (α i)} {σ : ∀ i, α i → ℝ}
    (h : ∀ i, (A i).LocalSum (σ i)) :
    (Format.pi A).LocalSum (fun j => ∑ᶠ i, σ i (j i)) := by
  let := Fintype.ofFinite ι
  simp only [finsum_eq_sum_of_fintype]
  refine sum (A := Format.pi A) (σ := fun i j => σ i (j i)) ?_
  intro i _
  exact (h i).comp (B := Format.pi A) (fun j : ∀ a, α a => j i) fun x => ⟨x, fun _ _ hij => hij i⟩

/-- Distribute the score as a sum over any nonempty finite set containing all
active sites. -/
theorem distribute {σ} (h : A.LocalSum σ) {s} (hs : s.Nonempty) (hA : A.On s) :
    ∃ c : X → α → ℝ,
      (∀ x i j, A.eqAt x i j → c x i = c x j) ∧
      ∀ i, ∑ x ∈ s, c x i = σ i := by
  classical
  obtain ⟨x₀,hx₀⟩ := hs
  have one {u : α → ℝ} {x} (hx : x ∈ s)
      (g : ∀ i j, A.eqAt x i j → u i = u j) :
      ∃ c : X → α → ℝ,
        (∀ y i j, A.eqAt y i j → c y i = c y j) ∧
        ∀ i, ∑ y ∈ s, c y i = u i := by
    refine ⟨(fun y i => if y = x then u i else 0), ?_, fun i => ?_⟩
    · intro y i j hij
      dsimp only
      split
      · subst y
        exact g i j hij
      · rfl
    · simp [hx]
  induction h with
  | const c => exact one hx₀ fun _ _ _ => rfl
  | site x h =>
    by_cases hx : x ∈ s
    · exact one hx h
    · exact one hx₀ fun i j _ => h i j (hA hx i j)
  | add _ _ h₁ h₂ =>
    obtain ⟨c,hc,ec⟩ := h₁
    obtain ⟨d,hd,ed⟩ := h₂
    exact ⟨fun x i => c x i + d x i,
      fun x i j hij => congrArg₂ (· + ·) (hc x i j hij) (hd x i j hij),
      fun i => by rw [Finset.sum_add_distrib, ec, ed]⟩

theorem direct {α : ι → Type} {A : ∀ i, Format X (α i)} {σ : ∀ i, α i → ℝ}
    (s : Finset X) (hs : s.Nonempty) (hA : ∀ i, (A i).On s)
    (h : ∀ i, (A i).LocalSum (σ i)) :
    (Format.direct s hs A hA).LocalSum (fun j => σ j.1 j.2) := by
  choose c hc ec using fun i => (h i).distribute hs (hA i)
  refine (sum (A := Format.direct s hs A hA) (s := s)
    (σ := fun x j => c j.1 x j.2) ?_).congr fun j => ec _ _
  intro x hx
  refine site x ?_
  intro j k hjk
  obtain ⟨i,a,b,rfl,rfl,hab⟩ := hjk hx
  exact hc i x a b hab

end OAI.NumberTheory.Langlands.Tensor.Format.LocalSum
