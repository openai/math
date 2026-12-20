module

public import OAI.NumberTheory.RankCircuits.Sharp.Payload.Peel

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload

open Real Module NumberField Filter Function

variable {K : Type} [Field K]


lemma geometric (n : ℕ) (b : ℝ) {h : ℝ} (hh : 0 < h) :
    ∑ i : Fin n, exp (b - i.val / h) ≤ (1+h) * exp b := by
  induction n generalizing b with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    positivity
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.val_zero, Nat.cast_zero, zero_div, sub_zero, add_mul, one_mul]
    refine add_le_add le_rfl (le_trans ?_ ((ih (b-1/h)).trans ?_))
    · exact (Finset.sum_congr rfl fun i _ => by rw [Fin.val_succ, Nat.cast_add, Nat.cast_one]; ring_nf).le
    rw [exp_sub, ← mul_div_assoc, div_le_iff₀ (exp_pos _), mul_right_comm h]
    gcongr
    have := Real.add_one_le_exp (1/h)
    field_simp at this
    linarith

def charge (H : ℝ) (N : ℕ) : ℝ :=
  1 + (H+1) * (N * (1+(H+1)))

lemma charged {H : ℝ} (hH : 0 < H) (N) : 1 ≤ charge H N :=
  le_add_of_nonneg_right (by positivity)

lemma supply [NumberField K] {H : ℝ} (hH : 0 < H) (z : Zoom K) :
    Digitizes z H (charge H (Fintype.card (Chip z))) := by
  intro w S
  let e := (Fintype.equivFin S).symm
  let n := Fintype.card S
  obtain ⟨s, hs⟩ := Strip.peel z w (fun i => e i)
  let N := Fintype.card (Chip z)
  let p : ℝ := N * (1+(H+1))
  let fee (x : Fin n × Chip z) := p + x.1.val / (H+1)
  have total : ∑ x, exp (-fee x) ≤ 1 := by
    simp only [Fintype.sum_prod_type, fee, neg_add, ← sub_eq_add_neg, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    apply (mul_le_mul_of_nonneg_left (geometric n (-p) (show 0 < H+1 by positivity))
      (Nat.cast_nonneg N)).trans
    rw [← mul_assoc, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), one_mul]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp p)
  refine ⟨{
    I := Fin n × Chip z
    bit := fun x => s.bit x.1 x.2
    bits := fun _ => s.bits _ _
    coeff := fun x => s.c x.1 x.2
    integral := fun _ => (s.size ..).integral
    repr := ?_
    cost := fee
    nonneg := fun _ => by dsimp [fee,p]; positivity
    total := total
    weighted := ?_ }⟩
  · intro x hx hb
    rw [Fintype.sum_prod_type]
    apply s.repr
    apply (hs x hb).2 (e.symm ⟨x, hx⟩)
    simp
  · intro σ hσ
    apply le_trans _ (mul_le_of_le_one_right (exp_pos _).le total)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    apply (mul_le_mul_of_nonneg_right ((s.size x.1 x.2).norm σ hσ) (exp_pos _).le).trans
    rw [← exp_add, ← exp_add, exp_le_exp]
    change _ ≤ 1 + (H+1)*p + w + -fee x
    unfold fee
    field_simp
    linarith

end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload

namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder

open Payload

theorem digitSupply : DigitSupply := by
  intro H hH
  have hH' : 0 < H := by linarith
  refine ⟨charge H (4 * Fintype.card chips.C), charged hH' _, ?_⟩
  intro K _ _ _ _
  refine ⟨fun σ => ?_, ⟨_, charged hH' _, supply hH' .wide⟩⟩
  rw [← focus_count σ]
  exact supply hH' (.focus σ)

end OAI.NumberTheory.RankCircuits.Sharp.Encoder
