module

public import OAI.ArithmeticGeometry.Langlands.FF.B.Basic
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Weight
public import OAI.ArithmeticGeometry.Langlands.Depth

/-!
# Depth at a gauge
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open ArithmeticGeometry.Langlands

open FF

variable {p : ℕ}

lemma pRad_nat (n : ℕ) : pRad p n = (p : ℝ)⁻¹ ^ n := by
  rw [pRad, Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast, inv_pow]

lemma pRad_int (i : ℤ) : pRad p i = (p : ℝ) ^ (-i) := by
  rw [pRad, ← Int.cast_neg, Real.rpow_intCast]

lemma pRad_mul (x y : ℝ) : pRad p (x*y) = pRad p x ^ y := by
  rw [pRad, pRad, neg_mul_eq_neg_mul, Real.rpow_mul (Nat.cast_nonneg _)]

variable [Fact p.Prime] [Theory]

/-- Depth at one circle. -/
def G (r : ℝ) (x : Plus p) (d : ℝ) : Prop :=
  B.gauss r x ≤ pRad p d

variable {r t : ℝ}

lemma G_one_iff (x : Plus p) (d : ℝ) :
    G 1 x d ↔ Deep p (restrict .unit x) d := by
  rw [Deep, B.norm_unit, restrict, B.gauss_res (by simp)]
  rfl

lemma exists_G (r : ℝ) (x : Plus p) : ∃ d, G r x d := by
  obtain ⟨d,hd⟩ := exists_pRad_eq p
    (add_pos_of_nonneg_of_pos (B.gauss_nonneg r x) zero_lt_one)
  exact ⟨d, by rw [G, hd]; linarith⟩

namespace G

variable {x y z : Plus p} {d e : ℝ}

lemma mono (hx : G r x d) (h : e ≤ d) : G r x e :=
  le_trans hx (pRad_le_pRad.mpr h)

lemma move (hx : G r x d) (hr : 0 < r) (h : r ≤ t) : G t x d :=
  (B.gauss_antitone x trivial hr (hr.trans_le h) h).trans hx

lemma zero : G r (0 : Plus p) d := by rw [G, B.gauss_zero]; exact pRad_nonneg ..

lemma neg (hx : G r x d) : G r (-x) d := by rw [G, B.gauss_neg]; exact hx

lemma add (hx : G r x d) (hy : G r y d) : G r (x+y) d :=
  (B.gauss_add ..).trans (max_le hx hy)

lemma sub (hx : G r x d) (hy : G r y d) : G r (x-y) d :=
  (B.gauss_sub ..).trans (max_le hx hy)

lemma symm (h : G r (x-y) d) : G r (y-x) d := neg_sub x y ▸ h.neg

lemma trans (h : G r (x-y) d) (k : G r (y-z) d) : G r (x-z) d :=
  sub_add_sub_cancel x y z ▸ h.add k

lemma sum {ι : Type*} {s : Finset ι} {f : ι → Plus p} (h : ∀ i ∈ s, G r (f i) d) :
    G r (∑ i ∈ s, f i) d :=
  B.gauss_sum_le (pRad_nonneg ..) h

lemma mul (hx : G r x d) (hy : G r y e) : G r (x*y) (d+e) := by
  rw [G, B.gauss_mul, pRad_add]
  exact mul_le_mul hx hy (B.gauss_nonneg ..) (pRad_nonneg ..)

lemma p_pow (n : ℕ) : G r ((p : Plus p) ^ n) n := by
  rw [G, B.gauss_pow, B.gauss_p, pRad_nat]

lemma shift (hx : G r x d) (n : ℕ) : G r ((p : Plus p)^n * x) (n + d) :=
  (p_pow _).mul hx

end G

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
