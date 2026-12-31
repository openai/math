module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tile.Close
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tile.Reader

/-!
# Reading errors

Dyadic readers are close to their physical real counterparts,
up to list errors at mesh scale.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tile

open Digit

variable [HAPI] {Ω : Type} {r n c f k : ℕ}
variable (R : Rate r) (p : FinLaw Ω)

omit [HAPI] in
lemma Rate.abs_digit (x : Digit n) : |x.toReal| ≤ R.size 0 := by
  rw [abs_of_nonneg x.toReal_nonneg]
  exact x.toReal_lt_one.le.trans (R.size_one _)

omit [HAPI] in
lemma Rate.abs_cell (x : Cell c f) : |Cell.val x| ≤ R.size 0 :=
  R.abs_digit _

lemma close_digit_add (M : ℝ) (X Y : Ω → Digit n) :
    Close R p M 2 (fun x => toReal (X x + Y x)) (fun x => (X x).toReal + (Y x).toReal) := by
  simp_rw [toReal_add]
  exact close_fract R p M fun _ => R.abs_add (R.abs_digit _) (R.abs_digit _)

lemma close_digit_sub (M : ℝ) (X Y : Ω → Digit n) :
    Close R p M 2 (fun x => toReal (X x - Y x)) (fun x => (X x).toReal - (Y x).toReal) := by
  simp_rw [toReal_sub]
  apply close_fract
  intro x
  exact R.abs_add (j := 0) (R.abs_digit _) (by rw [abs_neg]; exact R.abs_digit _)


lemma close_digit_box (n : ℕ) (X : Ω → ℝ) :
    Close R p (N n) 0 (fun x => (Digit.floor n (X x)).toReal) (fun x => Int.fract (X x)) := by
  apply Close.bound
  intro x
  rw [toReal_floor, sub_right_comm, sub_self, zero_sub, mul_neg,
    mul_div_cancel₀ _ (N_pos _).ne', abs_neg, abs_of_nonneg (Int.fract_nonneg _)]
  exact (Int.fract_lt_one _).le.trans (R.size_one _)

lemma close_digit_floor (n : ℕ) {X : Ω → ℝ} (h : ∀ x, |X x| ≤ R.size k) :
    Close R p (N n) (k+2) (fun x => (Digit.floor n (X x)).toReal) X := by
  simpa using (close_digit_box R p n X).trans (close_fract R p _ h)

lemma close_cell_floor (c f : ℕ) {X : Ω → ℝ} (h : ∀ x, |X x| ≤ R.size k) :
    Close R p (N (c+f)) (k+2) (fun x => Cell.val (Cell.floor c f (X x))) X := by
  simp only [Cell.val, Cell.raw_floor]
  exact close_digit_floor R p _ h

omit [HAPI] in
lemma Close.fine {R : Rate r} {p : FinLaw Ω} {X Y : Ω → ℝ}
    (h : Close R p (N f) k X Y) (c : ℕ) :
    Close R p (N (c+f)) k (fun x => X x / N c) (fun x => Y x / N c) :=
  h.via fun _ => by
    rw [N_add, mul_comm (N c), mul_assoc, ← sub_div, mul_div_cancel₀ _ (N_pos _).ne']


lemma close_cell_add (X Y : Ω → Cell c f) :
    Close R p (N (c+f)) 3 (fun x => Cell.val (X x + Y x))
      (fun x => Cell.val (X x) + Cell.val (Y x)) := by
  have coarse := close_digit_add R p (N (c+f)) (fun x => (X x).1) (fun x => (Y x).1)
  have fine := close_digit_add R p (N f) (fun x => (X x).2) (fun x => (Y x).2)
  apply (coarse.add (fine.fine c)).also
  intro x
  simp only [Cell.val_def, Prod.fst_add, Prod.snd_add]
  ring


lemma close_cell_sub (X Y : Ω → Cell c f) :
    Close R p (N (c+f)) 3 (fun x => Cell.val (X x - Y x))
      (fun x => Cell.val (X x) - Cell.val (Y x)) := by
  have coarse := close_digit_sub R p (N (c+f)) (fun x => (X x).1) (fun x => (Y x).1)
  have fine := close_digit_sub R p (N f) (fun x => (X x).2) (fun x => (Y x).2)
  apply (coarse.add (fine.fine c)).also
  intro x
  simp only [Cell.val_def, Prod.fst_sub, Prod.snd_sub]
  ring


lemma close_bend (c f : ℕ) {X Y : Ω → ℝ}
    (hX : ∀ x, |X x| ≤ R.size k) (hY : ∀ x, |Y x| ≤ R.size k) :
    Close R p (N (c+f)) (k+5) (fun x => Cell.val (bend c f (X x) (Y x)))
      (fun x => X x + Y x / N c) := by
  let Z x := N c * X x
  have hi := (close_digit_add R p (N f) _ _).trans
    ((close_digit_floor R p f hY).add (close_digit_box R p f Z))
  have lo := close_fract R p (N (c+f)) hX
  refine ((lo.add (hi.fine c)).also ?_).up (by omega)
  intro x
  rw [Cell.val_def, bend, toReal_floor]
  unfold Z
  ring


omit [HAPI] in
lemma Rate.abs_dot {ι : Type} [Fintype ι] (hι : Fintype.card ι ≤ r+16)
    {X Y : ι → ℝ} {k l : ℕ} (hX : ∀ i, |X i| ≤ R.size k) (hY : ∀ i, |Y i| ≤ R.size l) :
    |X ⬝ᵥ Y| ≤ R.size (max k l + 2) :=
  R.abs_sum hι fun i => R.abs_mul' (hX i) (hY i)

lemma Close.dot {R : Rate r} {p : FinLaw Ω} {ι : Type} [Fintype ι]
    (hι : Fintype.card ι ≤ r+16) {M : ℝ} {k l : ℕ} {A : ι → ℝ} {X Y : Ω → ι → ℝ}
    (hA : ∀ i, |A i| ≤ R.size k)
    (h : ∀ i, Close R p M l (fun x => X x i) (fun x => Y x i)) :
    Close R p M (max k l + 2) (fun x => A ⬝ᵥ X x) (fun x => A ⬝ᵥ Y x) :=
  Close.sum hι fun i => (h i).mul (hA i)

variable {A B : Fin r → ℝ}

lemma close_lowBend (hB : ∀ i, |B i| ≤ R.size 0) (X : Ω → Cell c f) (i) :
    Close R p (N (c+f)) 6 (fun x => Cell.val (lowBend B (X x) i))
      (fun x => B i * Cell.val (X x)) := by
  simp only [Cell.val_def (x := X _), mul_add, ← mul_div_assoc]

  apply close_bend <;> intro x <;> exact R.abs_mul' (hB i) (R.abs_digit _)

lemma close_highBend (hA : ∀ i, |A i| ≤ R.size 0) (X : Ω → Fin r → Cell c f) :
    Close R p (N (c+f)) 7 (fun x => Cell.val (highBend A (X x)))
      (fun x => A ⬝ᵥ fun i => Cell.val (X x i)) := by
  have eq (x) : (A ⬝ᵥ fun i => Cell.val (X x i)) =
      (A ⬝ᵥ fun i => (X x i).1.toReal) + (A ⬝ᵥ fun i => (X x i).2.toReal) / N c := by
    simp only [Cell.val_def, dotProduct, mul_add, Finset.sum_add_distrib, div_eq_mul_inv,
      ← mul_assoc, Finset.sum_mul]
  simp_rw [eq]
  apply close_bend <;> intro x <;>
    exact R.abs_dot (by simp) hA (fun _ => R.abs_digit _)

lemma close_low (S : Tile c f) (hB : ∀ i, |B i| ≤ R.size 0) (X : Ω → Word r c f) (i) :
    Close R p (N (c+f)) 8 (fun x => Cell.val ((S.low B (X x)).2 i))
      (fun x => Cell.val ((X x).2 i) - B i * Cell.val (X x).1) :=
  (close_cell_sub R p (fun x => (X x).2 i) _).trans
    ((Close.refl R p _ _).sub (close_lowBend R p hB (fun x => (X x).1) i))


lemma close_high (hA : ∀ i, |A i| ≤ R.size 0) (X : Ω → Word r c f) :
    Close R p (N (c+f)) 9 (fun x => Cell.val (highPerm A (X x)).1)
      (fun x => Cell.val (X x).1 + A ⬝ᵥ fun i => Cell.val ((X x).2 i)) :=
  (close_cell_add R p (fun x => (X x).1) _).trans
    ((Close.refl R p _ _).add (close_highBend R p hA (fun x => (X x).2)))

lemma close_highTier (hA : ∀ i, |A i| ≤ R.size 0) (X : Ω → Tier r n) :
    Close R p (N n) 6 (fun x => (highTier A (X x)).toReal)
      (fun x => (X x).1.toReal + A ⬝ᵥ fun i => ((X x).2 i).toReal) :=
  (close_digit_add R p _ (fun x => (X x).1) _).trans
    ((Close.refl R p _ _).add (close_digit_floor R p n (X :=
      fun x => A ⬝ᵥ fun i => ((X x).2 i).toReal)
      (fun _ => R.abs_dot (by simp) hA (fun _ => R.abs_digit _))))

lemma close_lowTier (hB : ∀ i, |B i| ≤ R.size 0) (X : Ω → Tier r n) (i) :
    Close R p (N n) 5 (fun x => (lowTier B (X x) i).toReal)
      (fun x => ((X x).2 i).toReal - B i * (X x).1.toReal) :=

  (close_digit_sub R p _ (fun x => (X x).2 i) _).trans
    ((Close.refl R p _ _).sub (close_digit_floor R p n
      (X := fun x => B i * (X x).1.toReal)
      (fun _ => R.abs_mul' (hB i) (R.abs_digit _))))

/-- Physical value of a remainder. -/
def residue (c : ℕ) (a : Digit f) := a.toReal / N c

omit [HAPI] in
lemma residue_inj (c : ℕ) :
    Function.Injective (fun a : Digit f => ⌊N (c+f) * residue c a⌋) := by
  have eq (a : Digit f) : ⌊N (c+f) * residue c a⌋ = a.val := by
    rw [N_add, mul_comm (N c), mul_assoc, residue, mul_div_cancel₀ _ (N_pos _).ne',
      N_mul_toReal, Int.floor_natCast]
  intro a b h
  simp only [eq] at h
  simpa using congrArg (fun x : ℤ => (x : Digit f)) h

lemma close_top (S : Tile c f) (X : Ω → Cell c f) :
    Close R p (N (c+f)) 2 (fun x => residue c (S.top (X x)))
      (fun x => Cell.val (X x) - Cell.val ((X x).1, S.rep (X x).1)) := by
  apply ((close_digit_sub R p (N f) (fun x => (X x).2) (fun x => S.rep (X x).1)).fine c).also
  intro x
  rw [residue, top, Cell.val_def, Cell.val_def]
  ring

lemma Close.digit_entropy {R : Rate r} {p : FinLaw Ω}
    {X : Ω → Digit n} {Y : Ω → ℝ} (h : Close R p (N n) k (fun x => (X x).toReal) Y) :
    p.entropy (fun x => X x - Digit.floor n (Y x)) ≤ R.cost (k+2) := by
  refine (HAPI.mono p _ ?_).trans h.floor_entropy
  intro x y hxy
  rw [← Digit.floor_toReal (X x), ← Digit.floor_toReal (X y)]
  simpa only [Digit.floor,Int.cast_sub] using congrArg (Int.cast : ℤ → Digit n) hxy

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tile
