module

public import OAI.NumberTheory.Transcendence.MumfordTate.B.HeightProbe

/-!
# Ultrametric tile bounds
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.B

open L Polynomial

variable {R T F U : Type}

section
variable [CommRing R] (f : Fee R)

/-- Lift fee coefficientwise on polynomials. -/
def uniFee : Fee R[X] where
  level n := {
    carrier := {p | ∀ i, f.Hit n (p.coeff i)}
    zero_mem' := fun i => by rw [coeff_zero]; exact f.zero
    neg_mem' := fun h i => by rw [coeff_neg]; exact (f.level n).neg_mem (h i)
    add_mem' := fun h g i => by rw [coeff_add]; exact (h i).add (g i)
  }
  mono := fun _ _ h _ g i => (g i).up h
  unit := fun i => by rw [coeff_one]; split; exact f.one; exact f.zero
  prod := fun h g i => by
    rw [coeff_mul]
    exact Fee.hit_sum fun j _ => (h _).mul (g _)

lemma uniFee_X (r) (n : ℕ) : (uniFee f).Hit n (X^r) := by
  intro i
  rw [coeff_X_pow]
  split; exact f.one; exact f.zero

lemma uniFee_C {x n} (h : f.Hit n x) : (uniFee f).Hit n (C x) := by
  intro i
  rw [coeff_C]
  split; exact h; exact f.zero

variable [Fintype F] [Fintype U] {s t : Shape} {D : ℕ} (M : Panel T F s t)

lemma fee_piece {z : Settings F U R} (hz : ∀ i, f.Hit D (z i)) (n : ℕ) :
    f.Mat (4*s.d*D) (M.piece z n) := by
  intro i j
  exact M.fee_up (z := C ∘ z) (fun k => uniFee_C f (hz k))
    (a := X) (by simpa using uniFee_X f 1 D) i j n

lemma fee_runPiece {z : Deck F U R} (hz : ∀ i, f.Hit D (z i)) (r l n : ℕ) :
    f.Mat (4*s.d*D) (M.runPiece r l l z n) := by
  have hh (k) : (uniFee f).Hit D (z.poly r k) := by
    rcases k with ((_|_)|_)
    · exact (uniFee_C f (hz _)).add ((uniFee_C f (hz _)).mul (uniFee_X f r 0))
    · exact uniFee_C f (hz _)
    · exact uniFee_C f (hz _)
  intro i j
  exact (fee_piece _ M hh n i.2 j.2).mul (uniFee_X f j.1 0) i.1
end

variable [NormedCommRing R]

lemma bound_mul {x y : R} {a b : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) :
    ‖x*y‖ ≤ a*b :=
  (norm_mul_le ..).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

lemma unit_left {x y : R} {a : ℝ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ a) :
    ‖x*y‖ ≤ a := by simpa using bound_mul hx hy

lemma unit_right {x y : R} {a : ℝ} (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ 1) :
    ‖x*y‖ ≤ a := by simpa using bound_mul hx hy

variable [IsUltrametricDist R]

lemma ultra_sum {I : Type} [Fintype I] {f : I → R} {a : ℝ} (ha : 0 ≤ a) (h : ∀ i, ‖f i‖ ≤ a) :
    ‖∑ i, f i‖ ≤ a :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ha (fun _ _ => h _)

variable [NormOneClass R] {B : ℝ} (hB : 1 ≤ B)

variable (R) in
def ultraFee : Fee R where
  level d := {
    carrier := {x | ‖x‖ ≤ B ^ d}
    zero_mem' := by simpa using pow_nonneg (zero_le_one.trans hB) d
    neg_mem' := by simp
    add_mem' := fun h g => (IsUltrametricDist.norm_add_le_max ..).trans (max_le h g)
  }
  mono := fun _ _ h _ g => le_trans g (pow_le_pow_right₀ hB h)
  unit := by change ‖(1:R)‖ ≤ _; simp
  prod := fun h g => (bound_mul h g).trans (pow_add ..).symm.le

section

variable [Fintype T] (W : Warp T U) (b : T → ℚ) (ι : ℚ →+* R) (lbl : R)
  {rd : F ⊕ T → R} {wd : F → R}
  (hr : ∀ i, ‖rd i‖ ≤ B) (hw : ∀ i, ‖wd i‖ ≤ B)
  (hs : ∀ i j, ‖ι (W.slopes i j)‖ ≤ B)

include hB hr hw hs
omit [NormOneClass R]

lemma deck_aux (k : (F ⊕ U) ⊕ F) :
    ‖(W.deck b ι rd wd lbl) (some (Sum.map some id k))‖ ≤ B^2 := by
  rcases k with ((_|_)|_)
  · exact (hr _).trans (le_self_pow₀ hB (by decide))
  · exact ultra_sum (sq_nonneg _) fun _ => (bound_mul (hr _) (hs _ _)).trans (sq _).symm.le
  · exact (hw _).trans (le_self_pow₀ hB (by decide))

lemma deck_bound (hb : ∀ i, ‖ι (b i)‖ ≤ B) (hl : ‖lbl‖ ≤ B)
    (k) : ‖(W.deck b ι rd wd lbl) k‖ ≤ B^2 := by
  rcases k with (_|((_|i)|i))
  · exact ultra_sum (sq_nonneg _) fun _ => (bound_mul (hr _) (hb _)).trans (sq _).symm.le
  · exact hl.trans (le_self_pow₀ hB (by decide))
  · exact deck_aux hB W b ι lbl hr hw hs (.inl i)
  · exact deck_aux hB W b ι lbl hr hw hs (.inr i)

variable [Fintype F] [Fintype U]

lemma tick_bound (ε : R) (shift : F ⊕ U → R)
    (h : ‖rd ⬝ᵥ W.vector b ι shift ε + lbl‖ ≤ B) (k) :
    ‖((W.deck b ι rd wd lbl).turn W.r ε).tick shift k‖ ≤ B^2 := by
  rcases k with ((_|i)|i)
  · have e := Settings.put_tick ((W.deck b ι rd wd lbl).turn W.r ε) shift 0 0
    rw [zero_add, zero_add, W.put_deck] at e
    simp only [Instr.read, Settings.put, dotProduct_zero, add_zero, zero_add] at e
    change ‖Settings.c (Settings.tick _ _)‖ ≤ _
    rw [← e]
    exact le_trans (by simpa [Warp.vector, dotProduct, Fintype.sum_sum_type, add_assoc] using h)
      (le_self_pow₀ hB (by decide))
  · exact deck_aux hB W b ι lbl hr hw hs (.inl i)
  · exact deck_aux hB W b ι lbl hr hw hs (.inr i)

end

variable [Fintype F] [Fintype U] {s t : Shape}
include hB

lemma piece_bound (M : Panel T F s t)
    {z : Settings F U R} (hz : ∀ i, ‖z i‖ ≤ B^2) (n : ℕ) (j i) :
    ‖M.piece z n j i‖ ≤ B^(4*s.d*2) :=
  fee_piece (ultraFee R hB) M (D := 2) hz n j i

lemma ultra_tile [Algebra ℚ R] [Fintype T] (W : Warp T U) (M : Panel T F s t)
    (l n : ℕ) {b : T → ℚ} {lbl : ℚ} {rd : F ⊕ T → R} {wd : F → R}
    (hr : ∀ i, ‖rd i‖ ≤ B) (hw : ∀ i, ‖wd i‖ ≤ B)
    (hs : ∀ i j, ‖algebraMap ℚ R (W.slopes i j)‖ ≤ B)
    (hb : ∀ i, ‖algebraMap ℚ R (b i)‖ ≤ B)
    (hl : ‖algebraMap ℚ R lbl‖ ≤ B) (j i) :
    ‖tile W M l n b lbl rd wd j i‖ ≤ B^(4*s.d*2) :=
  fee_runPiece (ultraFee R hB) M (D := 2)
    (deck_bound hB W b _ _ hr hw hs hb hl) _ _ _ j i

end OAI.NumberTheory.Transcendence.MumfordTate.B
