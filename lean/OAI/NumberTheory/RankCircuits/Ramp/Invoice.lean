/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module

public import OAI.NumberTheory.RankCircuits.Ramp.Stroke

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Ramp

open NSA Growth ScaleSeq Igneous

variable (E : EC.Env)

@[internal] def invoice (p : ℝˢ) (n : ℕˢ) : ℝˢ :=
  digits E n (fun j => due E p j ^ 2)

@[trop_trigger invoice]
theorem invoice_nonneg (p : ℝˢ) (n : ℕˢ) : 0 ≤ invoice E p n := by
  have bp := bitMass_pos E
  standardize with bp
  exact Finset.sum_nonneg (fun j _ => mul_nonneg (sq_nonneg _) bp.le)

variable {p q : ℝˢ} {n : ℕˢ}

/-- Tail split, with energy W per bit. -/
theorem invoice_split {k : ℕˢ} (k0 : length E p ≤ k) (kn : k ≤ n) :
    invoice E p n = invoice E p k + (n - (k:ℝˢ))*(W*bitMass E) := by
  have h (j : ℕˢ) (hj : k ≤ j) : due E p j ^ 2 * bitMass E = W * bitMass E := by
    rw [due_dark, gain_sq]
    rw [← not_le, ← lt_length]; cash
  standardize with h kn
  rw [← Finset.sum_range_add_sum_Ico _ kn]
  congr 1
  rw [Finset.sum_congr rfl (fun j hj => h j (Finset.mem_Ico.mp hj).1),
    Finset.sum_const,Nat.card_Ico,nsmul_eq_mul,Nat.cast_sub kn]

theorem invoice_head (lo : 2*W ≤ p) :
    invoice E p (length E p) ≤ 3*W^2 := by
  have wp : 0 ≤ W := by trop
  have ls := length_spec E (p:=p) (by trop)
  have near : p-2*W ≤ length E p * bitMass E := by cash [show bitMass E ≤ W by trop]
  refine (digits_upper E (f := fun j => due E p j ^ 2)
    (by intro; standardize; rfl) (by cash) near le_rfl wp ?_ ?_).trans ?_
  · intro j _ _
    cash [due_bounds E p j,gain_sq]
  · intro j hj
    rintro (early|late)
    · rw [due_bright E (by trop)]; cash
    · unfold bitDepth at late; cash [bitMass_pos E]
  · cash [show bitMass E ≤ W by trop]

theorem invoice_estimate (lo : 2*W ≤ p) (hi : p ≤ n * bitMass E) :
    |invoice E p n - W * (n * bitMass E - p)| ≤ 4*W^2 := by
  rw [invoice_split E le_rfl (length_le E hi)]
  cash [length_spec E (p:=p) (by trop),invoice_head E lo,show bitMass E ≤ W by trop,
    bitMass_pos E,invoice_nonneg E p (length E p)]

theorem invoice_debit (lo : 3*W ≤ p) (hi : p ≤ n * bitMass E)
    (ord : q ≤ p) (w : p-q ≤ 4*noiseCut) :
    invoice E q n ≤ invoice E p n + U^1040 := by
  rw [← sub_le_iff_le_add']
  have eq : invoice E q n - invoice E p n =
      digits E n (fun j => due E q j ^ 2 - due E p j ^ 2) := by
    standardize
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [eq]
  refine (digits_upper E (f := fun j => due E q j ^ 2 - due E p j ^ 2)
    (a := q - (W + cutoff)) (u := 2*(p-q+mesh))
    (by intro; standardize; rfl) (by trop) (by trop) hi (by trop) ?_ ?_).trans (by trop)
  · intro j _ _
    rw [sq_sub_sq]
    have d : due E q j - due E p j ≤ (p-q+mesh)/gain := by trop [theta_upper E ord j]
    have b : 0 ≤ due E q j - due E p j := by trop [due_mono E ord j]
    have s : due E q j + due E p j ≤ 2*gain := by trop
    cash [gain_pos]
  · intro j _
    rintro (early|late)
    · rw [due_bright E early,due_bright E (by cash),sub_self]
    · rw [due_dark E late,due_dark E (by cash),sub_self]

end OAI.NumberTheory.RankCircuits.Ramp
