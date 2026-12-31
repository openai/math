module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.High.Hermite
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Positivity

/-! # Size control on interpolation correction coefficients -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.High

open Polynomial Finset


def Wt (r : ℝ) (p : ℤ[X]) (B : ℝ) : Prop :=
  ∀ i : ℕ, |(p.coeff i : ℝ)| * r ^ i ≤ B

variable {r B D : ℝ} {p q : ℤ[X]}

lemma Wt.nonneg (hp : Wt r p B) : 0 ≤ B :=
  le_trans (by simp) (hp 0)

lemma Wt.mono (hp : Wt r p B) (h : B ≤ D) : Wt r p D :=
  fun i => (hp i).trans h

lemma Wt.one (r : ℝ) : Wt r 1 1 := by
  rintro (_ | i) <;> simp [coeff_one]

lemma Wt.X (hr : 0 ≤ r) (hp : Wt r p B) : Wt r (X * p) (r * B) := by
  rintro (_ | i)
  · simpa using mul_nonneg hr hp.nonneg
  · rw [coeff_X_mul, pow_succ, ← mul_assoc, mul_comm r]
    exact mul_le_mul_of_nonneg_right (hp i) hr

lemma Wt.C (hp : Wt r p B) {c : ℤ} (hc : |(c : ℝ)| ≤ D) : Wt r (C c * p) (D * B) := by
  intro i
  rw [coeff_C_mul, Int.cast_mul, abs_mul, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hp i) (abs_nonneg _)).trans
    (mul_le_mul_of_nonneg_right hc hp.nonneg)

lemma Wt.add (hr : 0 ≤ r) (hp : Wt r p B) (hq : Wt r q D) : Wt r (p + q) (B + D) := by
  intro i
  rw [coeff_add, Int.cast_add]
  refine (mul_le_mul_of_nonneg_right (abs_add_le ..) (pow_nonneg hr i)).trans ?_
  rw [add_mul]
  exact add_le_add (hp i) (hq i)

lemma Wt.neg (hp : Wt r p B) : Wt r (-p) B := by
  simpa [Wt]

lemma Wt.pow_mul {x : ℤ[X]} (hp : Wt r p B)
    (h : ∀ {v E}, Wt r v E → Wt r (x * v) (D * E)) (n : ℕ) :
    Wt r (x ^ n * p) (D ^ n * B) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
    exact h ih

lemma rangeWt {w B : ℝ} (hw : 0 ≤ w) (hB : 0 ≤ B) {m n : ℕ} (f : ℕ → ℤ)
    (h : ∀ i ∈ Ico m (n+1), |(f i : ℝ)| * w ≤ B) :
    |((∑ i ∈ Ico m (n+1), f i : ℤ) : ℝ)| * w ≤ 2 ^ n * B := by
  rw [Int.cast_sum]
  refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) hw).trans ?_
  rw [sum_mul]
  refine (sum_le_sum h).trans ?_
  rw [sum_const, nsmul_eq_mul, Nat.card_Ico]
  refine mul_le_mul_of_nonneg_right ?_ hB
  exact_mod_cast (Nat.sub_le ..).trans Nat.lt_two_pow_self

variable {Q γ : ℤ}

lemma hermite_wt (hQ : |(Q : ℝ)| ≤ r) (hγ : |(γ : ℝ)| ≤ r) (k : ℕ) :
    Wt r (taylor γ (hermite k Q)) ((12*r)^(4*k)) := by
  have hr := (abs_nonneg _).trans hQ
  have h1 {p B} (h : Wt r p B) : Wt r ((X + C γ) * p) (2*r*B) := by
    rw [add_mul, two_mul, add_mul]
    exact Wt.add hr (Wt.X hr h) (Wt.C h hγ)
  have h1' {p B} (h : Wt r p B) : Wt r ((X + C γ) * p) (3*r*B) :=
    (h1 h).mono <| mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) hr) h.nonneg
  have h2 {p B} (h : Wt r p B) : Wt r ((C Q - (X + C γ)) * p) (3*r*B) := by
    rw [sub_mul, sub_eq_add_neg, show 3*r = r + 2*r by ring, add_mul r]
    exact Wt.add hr (Wt.C h hQ) (h1 h).neg
  intro i
  rw [hermite, map_sum, finsetSum_coeff, show 12*r = 2*(2*(3*r)) by ring, mul_pow, mul_pow]
  apply rangeWt (pow_nonneg hr _) (by positivity)
  intro j hj
  have hj' := (mem_Ico.mp hj).2
  rw [bitTerm]
  simp only [taylor_mul, taylor_C, taylor_pow, taylor_X, map_sub]
  have hx := ((Wt.one r).pow_mul h2 (4*k-j)).pow_mul h1' j
  rw [mul_one, mul_one, ← pow_add, show j + (4*k-j) = 4*k by omega] at hx
  exact Wt.C hx (by
    rw [Int.cast_natCast, abs_of_nonneg (by positivity)]
    exact_mod_cast Nat.choose_le_two_pow _ _) i

/-- Weighted size control, with free decay factor `d`. -/
public lemma correction_bound (hQ : |(Q : ℝ)| ≤ r) {d : ℝ}
    (hd : 1 ≤ d) (hγ : |(γ : ℝ)| * d ≤ r) {i k : ℕ} (hi : i ≤ 4*k) :
    |(correction k Q γ i : ℝ)| * (r^i * d^k) ≤ 96^(4*k) * r^(4*k) := by
  have hr := (abs_nonneg _).trans hQ
  have hd' := zero_le_one.trans hd
  have hwt := hermite_wt hQ (γ := -γ) (by
    rw [Int.cast_neg, abs_neg]
    exact (le_mul_of_one_le_right (abs_nonneg _) hd).trans hγ) k
  rw [correction, pad_tail, finsetSum_coeff, ← mul_pow,
    show 96*r = 2*(4*(12*r)) by ring, mul_pow, mul_pow]
  apply rangeWt (by positivity) (by positivity)
  intro j hj
  obtain ⟨hj, hj'⟩ := mem_Ico.mp hj
  rw [padTerm, coeff_C_mul, coeff_taylor_hasse]
  generalize h : (taylor (-γ) (hermite k Q)).coeff (i+j) = c
  simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, abs_mul, abs_pow, Nat.abs_cast]
  calc
    _ = (i+j).choose i * (|(c : ℝ)| * (r^i * (|(γ : ℝ)|^j * d^k))) := by ring
    _ ≤ _ := by
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · norm_cast
        refine (Nat.choose_le_two_pow _ _).trans ?_
        rw [show 4 = 2*2 from rfl, mul_pow, ← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      · rw [← h]
        refine le_trans ?_ (hwt (i+j))
        rw [pow_add]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr _)
        refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd hj) (by positivity)).trans ?_
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hγ j

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.High
