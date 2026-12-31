module

public import OAI.NumberTheory.Langlands.LatticeModifications.Obstruction.Book
public import OAI.NumberTheory.Langlands.FinLaw.Pi

/-!
# Statistics and second moments in the width argument
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Obstruction

namespace Params

/-- Work at scaling `c`: divide all degrees by this in the energy. -/
def c (q : Params) : ℝ := q.H ^ 16 * √q.K

/-- Budget for a layer's energy fluctuation, in units of squared acquisition (`1/c²`). -/
def budget (q : Params) (v : ℝ) : ℝ :=
  2 * (q.H ^ 2 + v) / q.c ^ 2

namespace Valid

variable {q : Params}

lemma H_one (h : q.Valid) : 1 ≤ q.H := (by norm_num : (1 : ℝ) ≤ 16).trans h.hH

lemma H_pos (h : q.Valid) : 0 < q.H := zero_lt_one.trans_le h.H_one

lemma K_pos (h : q.Valid) : 0 < q.K := zero_lt_one.trans_le h.hK

lemma R_pos (h : q.Valid) : 0 < q.R := h.K_pos.trans_le h.k_le

lemma c_one (h : q.Valid) : 1 ≤ q.c :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ h.H_one) (Real.one_le_sqrt.mpr h.hK)

lemma c_pos (h : q.Valid) : 0 < q.c := zero_lt_one.trans_le h.c_one

end Valid
end Params

/-- Per-answer statistics, already scaled. -/
structure Stats (L : Type) where
  law : FinLaw L
  cost : L → ℝ
  μ : L → ℝ
  a : L → ℝ

namespace Stats

variable {L P I K S : Type} (t : Stats L)

def iid (P : Type) [Finite P] : FinLaw (P → L) :=
  .pi fun _ => t.law

def rate (q : Params) : ℝ := q.K * t.law.expect t.a

structure Good (t : Stats L) (q : Params) : Prop where
  cost_nonneg (l : L) : 0 ≤ t.cost l
  a_nonneg (l : L) : 0 ≤ t.a l
  signal : q.H ^ 6 ≤ t.rate q
  center : t.law.expect t.μ = 0
  sq (l : L) (hl : l ∈ t.law.support) : t.μ l ^ 2 + t.a l ^ 2 ≤ t.cost l
  cost : q.H ^ 24 * q.K * t.law.expect t.cost ≤ 1

variable [Fintype P] [Fintype I] [Fintype K]

def V (l : P → L) : ℝ := ∑ i, t.cost (l i)

def σ (l : P → L) : ℝ := ∑ i, t.μ (l i)

def A (l : P → L) : ℝ := ∑ i, t.a (l i)

/-- RMS mismatch of row signals from predicted rate (weighted signs `w`). -/
def mismatch (q : Params) (Λ : FinLaw S) (w : I → S → ℝ) (l : I × K → L) : ℝ :=
  √(Λ.expect fun s => (∑ i, (t.rate q - t.A (fun k => l (i,k))) * w i s)^2)

open FinLaw

lemma expect_sq (f : P → L → ℝ) (hf : ∀ i, t.law.expect (f i) = 0) :
    (t.iid P).expect (fun l => (∑ i, f i (l i))^2) =
      ∑ i, t.law.expect (fun x => f i x ^ 2) := by
  classical
  unfold iid
  simp_rw [pow_two, Finset.sum_mul_sum, expect_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single i]
  · exact expect_eval_pi (fun _ => t.law) i (fun x => f i x * f i x)
  · intro j hj
    let p : P → FinLaw L := fun _ => t.law
    simpa only [Function.update_eq_self, Function.update_self, Function.update_of_ne hj,
      expect_mul_const, show (p i).expect (f i) = 0 from hf i, zero_mul, expect_const] using
        expect_update_pi p i (p i) (fun l => f i (l i) * f j (l j))

namespace Good

variable {t} {q : Params}

lemma V_nonneg (h : t.Good q) (l : P → L) : 0 ≤ t.V l :=
  Finset.sum_nonneg fun _ _ => h.cost_nonneg _

lemma A_nonneg (h : t.Good q) (l : P → L) : 0 ≤ t.A l :=
  Finset.sum_nonneg fun _ _ => h.a_nonneg _

lemma expect_Vσ (h : t.Good q) :
    (t.iid P).expect (fun l => t.V l + t.σ l ^ 2) ≤
      Fintype.card P * (2 * t.law.expect t.cost) := by
  rw [expect_add]
  unfold V σ
  rw [expect_sum, t.expect_sq (fun _ => t.μ) (fun _ => h.center), ← Finset.sum_add_distrib]
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [two_mul]
  refine add_le_add (expect_eval_pi (fun _ => t.law) i t.cost).le ?_
  exact expect_mono _ fun x hx => le_trans (le_add_of_nonneg_right (sq_nonneg _)) (h.sq x hx)

lemma centered (h : t.Good q) :
    t.law.expect (fun x => (t.law.expect t.a - t.a x) ^ 2) ≤ t.law.expect t.cost := by
  simp only [sub_sq, expect_add, expect_sub, expect_const_mul, expect_const]
  apply le_trans (add_le_of_nonpos_left _)
  · exact expect_mono _ fun x hx => le_trans (le_add_of_nonneg_left (sq_nonneg _)) (h.sq x hx)
  · nlinarith

lemma expect_mismatch (h : t.Good q) (hK : q.K = Fintype.card K)
    (Λ : FinLaw S) (w : I → S → ℝ) (hw : ∀ i s, |w i s| = 1) :
    (t.iid (I × K)).expect (fun l => t.mismatch q Λ w l ^ 2) ≤
      Fintype.card (I × K) * t.law.expect t.cost := by
  unfold mismatch
  simp_rw [Real.sq_sqrt (Λ.expect_nonneg fun _ _ => sq_nonneg _)]
  rw [expect_comm]
  refine Λ.expect_le fun s _ => ?_
  simp only [rate, A, hK, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  simp_rw [← Fintype.sum_prod_type']
  rw [expect_sq t (fun ik : I × K => fun x => (t.law.expect t.a - t.a x) * w ik.1 s)]
  · refine Finset.sum_le_sum fun ik _ => ?_
    simpa only [mul_pow, show w ik.1 s ^ 2 = 1 by rw [← sq_abs, hw, one_pow], mul_one] using
      h.centered
  · intro i
    rw [expect_mul_const, expect_sub, expect_const, sub_self, zero_mul]

/-- Row errors admit a favorable bound. -/
lemma row_err (h : t.Good q) (hq : q.Valid) (hK : q.K = Fintype.card K) (i : I) :
    (t.iid (I × K)).expect (fun l =>
      let li := fun k => l (i,k)
      16 + 8 * (t.V li + t.σ li ^ 2)) ≤ q.H ^ 4 := by
  have em : (t.iid (I × K)).map (fun l k => l (i,k)) = t.iid K :=
    map_reindex_pi _ (fun k => (i,k)) fun _ _ e => (Prod.mk.inj e).2

  let f := fun l : K → L => t.V l + t.σ l ^ 2
  rw [expect_add, expect_const, expect_const_mul]
  rw [← expect_map (t.iid (I × K)) (fun l k => l (i,k)) f, em]
  have cost : q.K * t.law.expect t.cost ≤ 1 :=
    le_trans (by
      rw [mul_assoc]
      exact le_mul_of_one_le_left
        (mul_nonneg hq.K_pos.le (expect_nonneg _ fun _ _ => h.cost_nonneg _))
        (one_le_pow₀ hq.H_one)) h.cost
  have hp : 32 ≤ q.H ^ 4 := le_trans (by norm_num : (32 : ℝ) ≤ 16 ^ 4)
    (pow_le_pow_left₀ (by norm_num) hq.hH _)
  have he : (t.iid K).expect f ≤ q.K * (2 * t.law.expect t.cost) :=
    hK.symm ▸ h.expect_Vσ
  linarith only [he, cost, hp]

lemma total_err (h : t.Good q) (hq : q.Valid)
    (hI : q.R = Fintype.card I) (hK : q.K = Fintype.card K)
    (Λ : FinLaw S) (w : I → S → ℝ) (hw : ∀ i s, |w i s| = 1) :
    (t.iid (I × K)).expect (fun l =>
      q.H ^ 4 * q.R + 8 * q.H ^ 24 * (t.V l + t.σ l ^ 2 + t.mismatch q Λ w l ^ 2)) ≤
        2 * q.H ^ 4 * q.R := by
  rw [expect_add, expect_const, expect_const_mul, expect_add]
  refine le_trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (add_le_add h.expect_Vσ (h.expect_mismatch hK Λ w hw)) (by positivity))) ?_
  rw [Fintype.card_prod, Nat.cast_mul, ← hI, ← hK]
  have hp : 24 ≤ q.H ^ 4 := le_trans (by norm_num : (24 : ℝ) ≤ 16 ^ 4)
    (pow_le_pow_left₀ (by norm_num) hq.hH _)
  have := hq.R_pos
  linear_combination 24 * q.R * h.cost + q.R * hp

end Good
end Stats

namespace Tally

variable {q : Params} {L : Type}

def stats (t : Tally L) (q : Params) (law : FinLaw L) : Stats L where
  law := law
  cost l := q.budget (t.v l)
  μ l := t.μ l / q.c
  a l := t.a l / q.c

lemma Fits.stats_good [Fintype L] {t : Tally L} (ht : t.Fits q)
    (hq : q.Valid) (law : FinLaw L) (hp : ⇑law = t.p)
    (hsq : ∀ l, 0 < t.p l → t.μ l ^ 2 + t.a l ^ 2 ≤ 2 * (q.H ^ 2 + t.v l)) :
    (t.stats q law).Good q := by
  unfold stats
  constructor <;> dsimp only [Stats.rate, Params.budget]
  · intro l
    have := ht.v_nonneg l
    positivity
  · exact fun l => div_nonneg (ht.a_nonneg l) hq.c_pos.le
  · simp only [div_eq_mul_inv, FinLaw.expect_mul_const]
    rw [law.expect_univ, hp, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ hq.c_pos]
    unfold Params.c
    linear_combination
      √q.K * ht.signal +
      √q.K * pow_le_pow_right₀ hq.H_one (show 22 ≤ 32 by decide) +
      (∑ l, t.p l * t.a l) * Real.sq_sqrt hq.K_pos.le
  · simp only [div_eq_mul_inv, FinLaw.expect_mul_const]
    rw [law.expect_univ, hp, ht.center, zero_mul]
  · intro l hl
    rw [div_pow, div_pow, ← add_div]
    exact div_le_div_of_nonneg_right (hsq l (hp ▸ law.pos hl)) (sq_nonneg _)

  · simp only [div_eq_mul_inv, FinLaw.expect_mul_const, FinLaw.expect_const_mul, FinLaw.expect_add,
      FinLaw.expect_const]
    rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hq.c_pos 2), Params.c,
      mul_pow, Real.sq_sqrt hq.K_pos.le, law.expect_univ, hp]
    have := hq.K_pos
    have h6 : 4 ≤ q.H ^ 6 := le_trans (by norm_num : (4 : ℝ) ≤ 16 ^ 6)
      (pow_le_pow_left₀ (by norm_num) hq.hH _)
    linear_combination
      2 * q.H ^ 24 * q.K * ht.cost + q.H ^ 26 * q.K * h6

end Tally
end OAI.NumberTheory.Langlands.LatticeModifications.Obstruction
