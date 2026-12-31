module

public import OAI.NumberTheory.Langlands.Tensor.Modular.Grid.Deck

/-!
# Splitting coefficients within a triangular presentation

Key trick: merge branches, paying just once per word.
Use the two versions ("sides") of cards. Suppose we want to express a
given linear combination with arbitrary coefficients of the first
versions. We are allowed one arbitrary coefficient per card. Split that
coefficient into two, match each piece with the corresponding side of
the card. We can solve for the coefficients by descending weight.

This works since each of the card differences lies in the span of
lower cards. When splitting the coefficients, control the cost of
each part on its side. Thus high-weight card contributions are
negligible on that side.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Modular.Grid

variable {K : Type} [Field K]

private theorem solve {J : Type} [Fintype J] (w : J → ℝ)
    (M : J → J → K) (one : ∀ i, M i i = 1)
    (tri : ∀ i j, M i j ≠ 0 → j ≠ i → w j < w i)
    (a b : K → K) (h : ∀ x, a x + b x = x) (c : J → K) :
    ∃ z : J → K, ∀ j, c j = a (z j) + ∑ i, b (z i) * M i j := by
  classical
  let before i j := w j < w i
  have : IsTrans J before := ⟨fun _ _ _ hi hj => lt_trans hj hi⟩
  have : Std.Irrefl before := ⟨fun _ => lt_irrefl _⟩
  have wf := Finite.wellFounded_of_trans_of_irrefl before
  let step (j : J) (f : ∀ i, before i j → K) :=
    c j - ∑ i ∈ Finset.univ.erase j, (if hi : before i j then b (f i hi) else 0) * M i j
  let z := wf.fix (C := fun _ => K) step
  refine ⟨z, fun j => ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), one, mul_one,
    ← add_assoc, h]
  symm
  rw [← eq_sub_iff_add_eq]
  refine (wf.fix_eq step j).trans ?_
  unfold step
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  split
  · rfl
  next hij =>
    have : M i j = 0 := by
      by_contra ne
      exact hij (tri i j ne (Finset.mem_erase.mp hi).1.symm)
    rw [this, mul_zero, mul_zero]

namespace Deck

variable {α : Type} {L C m : ℝ} {P : Set (α → K)} {t : α → K}

private theorem balance (D : Deck L P t C m)
    (split : K → Bool → K) (h : ∀ x, x = ∑ s, split x s) :
    ∃ z : D.J → K, t = ∑ s, ∑ i, split (z i) s • D.v i s := by
  choose M one tri he using D.tri
  obtain ⟨c, hc⟩ := D.gen
  obtain ⟨z, hz⟩ := solve D.w M one tri (fun x => split x false) (fun x => split x true)
    (fun x => by rw [add_comm]; simpa using (h x).symm) c
  refine ⟨z, ?_⟩
  rw [Fintype.sum_bool, add_comm]
  funext a
  simp only [hc, hz, add_mul, Finset.sum_add_distrib, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, he, Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  exact congrArg (_ + ·) Finset.sum_comm

variable [CharZero K]

theorem make {d b : ℝ} (D : Deck L P t C m)
    (hm : 1 ≤ m) (hL : 0 ≤ L)
    (slope : 2*C+d+2*m ≤ L*m)
    (split : ∀ x : K, ∃ z : Bool → K, x = ∑ s, z s ∧ ∀ s, Side s (z s) C)
    (reduce : ∀ x : K, ∃ y, Bits y b ∧ Error (x-y) (-(d+3*m+C))) :
    Make P t b (3*m) (-d) := by
  choose f eq hf using split
  obtain ⟨z, hz⟩ := D.balance f eq
  have card (s i) : Make P (f (z i) s • D.v i s) b m (-(d+2*m)) := by
    rcases le_total (D.w i) m with low|high
    · have p := ((D.paid i s).mono low).smul (f (z i) s)
      exact (p.make D.bits reduce).mono le_rfl le_rfl (by linarith)
    · apply Make.error
      intro a
      have term := (hf (z i) s).mul (D.side i s a)
      exact term.error.mono (by linarith [mul_le_mul_of_nonneg_left high hL])
  rw [hz]
  exact (Make.sum (fun s => Make.sum (card s) D.fits) Fits.bool).mono le_rfl
    (by linarith) (by linarith)

end Deck
end OAI.NumberTheory.Langlands.Tensor.Modular.Grid
