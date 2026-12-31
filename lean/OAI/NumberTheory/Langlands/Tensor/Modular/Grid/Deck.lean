module

public import OAI.NumberTheory.Langlands.Tensor.Modular.Grid.Purchase
public import OAI.NumberTheory.Langlands.Tensor.Modular.Toggle

/-!
# Tractable triangular presentations of arrays
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Modular.Grid

variable {K : Type} [Field K]

variable {α : Type}

/-- `t` can be written in the span of a "deck" of at most `2^m` cards.
Each card is a pair of arrays; they are congruent modulo lower cards.
The bigger the card's weight, the more rank we may have to pay for it,
but the smaller the cost bound it satisfies (each array on its own
side).

`L` (slope) is a global parameter. In products both budgets `C` (base bit
cost) and `m` are additive. -/
structure Deck (L : ℝ) (P : Set (α → K)) (t : α → K) (C m : ℝ) where
  J : Type
  [fin : Fintype J]
  v : J → Bool → α → K
  w : J → ℝ
  fits : Fits J m
  tri (j) : ∃ z : J → K,
    z j = 1 ∧ (∀ k, z k ≠ 0 → k ≠ j → w k < w j) ∧
    ∀ a, v j true a = ∑ k, z k * v k false a
  side (j s a) : Side s (v j s a) (C - L*w j)
  paid (j s) : Paid P (v j s) (w j)
  gen : ∃ z : J → K, ∀ a, t a = ∑ j, z j * v j false a
  bits (x) (_ : x ∈ P) (a) : Bits (x a) C

attribute [instance] Deck.fin

section

variable [CharZero K] {ι : Type} [Fintype ι] {γ : ι → Type}

private theorem side_pi {s} {f : ι → K} {c : ι → ℝ} (h : ∀ i, Side s (f i) (c i)) :
    Side s (∏ᶠ i, f i) (∑ i, c i) := by
  rw [finprod_eq_prod_of_fintype]
  cases s
  · exact Denom.prod fun i _ => h i
  · exact Arch.prod fun i _ => h i

theorem deck_grid {L : ℝ} {p : ∀ i, Set (γ i → K)} {f : ∀ i, γ i → K}
    {C m : ι → ℝ} (h : ∀ i, Nonempty (Deck L (p i) (f i) (C i) (m i))) :
    Nonempty (Deck L (grid p) (tpi f) (∑ i, C i) (∑ i, m i)) := by
  classical
  let d i := Classical.choice (h i)
  refine ⟨{
    J := ∀ i, (d i).J
    v := fun j s => tpi fun i => (d i).v (j i) s
    w := fun j => ∑ i, (d i).w (j i)
    fits := fits_pi fun i => (d i).fits
    tri := fun j => ?_
    side := fun j s a => ?_
    paid := fun j s => Paid.grid fun i => (d i).paid _ _
    gen := ?_
    bits := ?_
  }⟩
  · choose z hz hl he using fun i => (d i).tri (j i)
    refine ⟨fun k => ∏ i, z i (k i), by simp [hz], fun k hk ne => ?_, expand _ z he⟩
    have lt (i) := hl i (k i) (Finset.prod_ne_zero_iff.mp hk i (Finset.mem_univ i))
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
    refine Finset.sum_lt_sum (fun l _ => ?_) ⟨i, Finset.mem_univ i, lt i hi⟩
    by_cases e : k l = j l
    · rw [e]
    · exact (lt l e).le
  · rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact side_pi fun i => (d i).side ..
  · choose z hz using fun i => (d i).gen
    exact ⟨_, expand _ z hz⟩
  · rintro _ ⟨g, hg, rfl⟩ a
    rw [tpi, finprod_eq_prod_of_fintype]
    exact Bits.prod fun i _ => (d i).bits _ (hg i) _

end

end OAI.NumberTheory.Langlands.Tensor.Modular.Grid
