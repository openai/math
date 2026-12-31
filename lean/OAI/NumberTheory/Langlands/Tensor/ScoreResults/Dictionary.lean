module

public import OAI.NumberTheory.Langlands.Tensor.ScoreResults.Target
public import OAI.NumberTheory.Langlands.Tensor.Direct
import OAI.NumberTheory.Langlands.Tensor.Format.LocalSum.LocalPi

/-!
# Rectangular arrays and score rules
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.ScoreResults

open scoped Classical

variable {X ι : Type} [Fintype ι] (f : ι → X)
  {α : ι → Type} (σ : ∀ i, α i → ℝ)

def legs : Letters (Format.legs (α := α) f) ι where
  place := f
  weight i j := σ i (j i)
  respects i _ _ h := congrArg _ ((Format.legs_eqAt ..).mp h i rfl)

variable {n : ℕ}

/-- Counts in a word per letter of each leg. -/
def counts (j : Fin n → ∀ i, α i) (i : ι) (a : α i) : ℕ :=
  ∑ m, if j m i = a then 1 else 0

variable [∀ i, Fintype (α i)]

theorem counts_dot (j : Fin n → ∀ i, α i) :
    ∑ᶠ m, (legs f σ).score (j m) = ∑ i, ∑ a, counts j i a * σ i a := by
  rw [finsum_eq_sum_of_fintype]
  unfold Letters.score counts
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Nat.cast_sum, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := α i))]
  simp [legs]

def fullCounts : Scheme (Format.legs f) (legs f σ).score where
  Label _ := ∀ i, α i → ℕ
  sector := counts
  total h := by rw [counts_dot, counts_dot, h]
  exchange j e := by
    funext i a
    exact Equiv.sum_comp e (fun m => if j m i = a then 1 else 0)
  box := by
    intro n j k hk
    change counts k = counts j
    funext i a
    obtain ⟨l, hl, e⟩ := hk (f i)
    change counts l = counts j at hl
    rw [← hl]
    apply Finset.sum_congr rfl
    intro m _
    rw [(Format.legs_eqAt ..).mp (e m) i rfl]

variable {κ K : Type} [Finite κ] [Field K] {β : κ → ι → Type}
  [∀ k i, Finite (β k i)] {p : Price X K} {τ}

/-- Rectangular direct sum (disjoint union of the index types at
each leg; zero padded as usual). -/
theorem direct_blocks (hp : p.ScoreLaw τ) {s : Finset X} (hs : s.Nonempty) (hf : Set.range f = s)
    (t : ∀ k, (∀ i, β k i) → K)
    (ψ : ∀ i, (Σ k, β k i) → ℝ) :
    p.score (Format.legs f)
      (pad (fun z : (Σ k, ∀ i, β k i) => fun i => ⟨z.1, z.2 i⟩) (fun z => t z.1 z.2))
      (legs f ψ).score =
    soft (p.width τ s + τ.side)
      (fun k => p.score (Format.legs f) (t k) (legs f (fun i a => ψ i ⟨k, a⟩)).score) := by
  have on k : (Format.legs (α := β k) f).On s := by
    intro x hx _ _
    rw [Format.legs_eqAt]
    exact fun i e => (hx ((Set.ext_iff.mp hf x).mp ⟨i, e⟩)).elim
  let h k := (legs f (fun i a => ψ i ⟨k, a⟩)).localSum
  refine Eq.trans ?_ (hp.direct s hs _ on t _ h)
  have enc := Format.direct_blocks hf hs _ on (fun _ => id) (fun _ => .id)
  exact (hp.pad _ (Pads.pad _ _ enc) (.direct s hs on h) (legs f ψ).localSum (fun _ _ => rfl)).symm

end OAI.NumberTheory.Langlands.Tensor.ScoreResults
