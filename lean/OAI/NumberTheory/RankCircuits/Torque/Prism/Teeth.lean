module

public import OAI.NumberTheory.RankCircuits.Torque.Prism.Rail
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Prism

def Teeth (m r : ℕ) : Prop := 0 < m ∧ r ∣ m

def toll (r j : ℕ) : ℝ := (j+1/2) / r

def tooth (m r i : ℕ) : ℕ := i / (m/r)

def center (m r i : ℕ) : ℝ := toll r (tooth m r i)

def jitter {m : ℕ} (r : ℕ) (i : Fin m) : ℝ := 2*center m r i - 1

namespace Teeth

variable {m r : ℕ}

lemma pos (h : Teeth m r) : 0 < r := Nat.pos_of_dvd_of_pos h.2 h.1

lemma step (h : Teeth m r) : 0 < m/r :=
  Nat.div_pos (Nat.le_of_dvd h.1 h.2) h.pos

lemma mult (h : Teeth m r) : r * (m/r) = m := Nat.mul_div_cancel' h.2

lemma limit (h : Teeth m r) {i k : ℕ} (l : i < k*m) :
    tooth m r i < k*r := by
  rw [tooth, Nat.div_lt_iff_lt_mul h.step, mul_assoc, h.mult]
  exact l

lemma tooth_lt (h : Teeth m r) {i} (l : i < m) : tooth m r i < r := by
  simpa using h.limit (k := 1) (by simpa using l)


lemma bounds (h : Teeth m r) (i : ℕ) :
    tooth m r i * (m/r) ≤ i ∧ i < (tooth m r i + 1) * (m/r) :=
  ⟨Nat.div_mul_le_self .., (Nat.div_lt_iff_lt_mul h.step).mp (Nat.lt_succ_self _)⟩

lemma tooth_flip (h : Teeth m r) {i j k} (p : i + j + 1 = k*m) :
    tooth m r i + tooth m r j + 1 = k*r := by
  obtain ⟨a,b⟩ := h.bounds i
  obtain ⟨c,d⟩ := h.bounds j
  have left : tooth m r i + tooth m r j < k*r := by
    rw [← Nat.mul_lt_mul_right h.step, mul_assoc k, h.mult, add_mul]
    omega
  have right : k*r < (tooth m r i+1) + (tooth m r j+1) := by
    rw [← Nat.mul_lt_mul_right h.step, mul_assoc k, h.mult, add_mul]
    omega
  omega

lemma tooth_add (h : Teeth m r) (i) : tooth m r (m+i) = r + tooth m r i := by
  unfold tooth
  nth_rw 1 [← h.mult]
  rw [mul_comm r, Nat.mul_add_div h.step]

lemma center_flip (h : Teeth m r) {i j k} (p : i+j+1 = k*m) :
    center m r i + center m r j = k := by
  have q := congrArg (fun t : ℕ => (t : ℝ)) (h.tooth_flip p)
  push_cast at q
  unfold center toll
  rw [← add_div, div_eq_iff (by exact_mod_cast h.pos.ne')]
  linarith

lemma center_add (h : Teeth m r) (i) : center m r (m+i) = 1 + center m r i := by
  unfold center toll
  rw [h.tooth_add, Nat.cast_add, add_assoc, add_div, div_self (by exact_mod_cast h.pos.ne')]


lemma center_nonneg (m r i : ℕ) : 0 ≤ center m r i := by
  unfold center toll; positivity

lemma center_le (h : Teeth m r) {i k} (l : i < k*m) : center m r i ≤ k := by
  have p : (tooth m r i : ℝ)+1 ≤ (k:ℝ)*r := by exact_mod_cast h.limit l
  rw [center, toll, div_le_iff₀ (by exact_mod_cast h.pos)]
  linarith

lemma center_mono (m r : ℕ) : Monotone (center m r) := by
  intro i j h
  have : i/(m/r) ≤ j/(m/r) := Nat.div_le_div_right h
  unfold center toll tooth
  exact div_le_div_of_nonneg_right (add_le_add (by exact_mod_cast this) le_rfl) (by positivity)

lemma center_error (h : Teeth m r) (i) :
    |center m r i - i/m| ≤ 1/2 / r := by
  have r0 : 0 < (r:ℝ) := by exact_mod_cast h.pos
  have s0 : 0 < ((m/r : ℕ):ℝ) := by exact_mod_cast h.step
  rw [le_div_iff₀ r0, ← abs_of_pos r0, ← abs_mul, sub_mul, center, toll,
    div_mul_cancel₀ _ r0.ne', div_mul_eq_mul_div, ← div_div_eq_mul_div,
    show (m:ℝ) / r = ((m/r : ℕ):ℝ) by
      rw [div_eq_iff r0.ne', mul_comm]; exact_mod_cast h.mult.symm]
  have a : (tooth m r i : ℝ) ≤ i / ((m/r : ℕ):ℝ) := by
    rw [le_div_iff₀ s0]
    exact_mod_cast (h.bounds i).1
  have b : (i : ℝ) / ((m/r : ℕ):ℝ) ≤ (tooth m r i : ℝ)+1 := by
    rw [div_le_iff₀ s0]
    exact_mod_cast (h.bounds i).2.le
  rw [abs_le]
  constructor <;> linarith

lemma jitter_abs (h : Teeth m r) (i : Fin m) : |jitter r i| ≤ 1 := by
  have p := h.center_le (i := i) (k := 1) (by simp)
  norm_num at p
  rw [jitter, abs_le]
  constructor <;> linarith [center_nonneg m r i]

lemma jitter_mono (m r : ℕ) : Monotone (jitter (m := m) r) := by
  intro i j l
  unfold jitter
  linarith [center_mono m r (show i.val ≤ j.val from l)]

lemma jitter_rev (h : Teeth m r) (i : Fin m) : jitter r i.rev = - jitter r i := by
  have e := h.center_flip (i := i.rev) (j := i) (k := 1) (by rw [Fin.val_rev]; omega)
  rw [Nat.cast_one] at e
  unfold jitter
  linarith

lemma jitter_sum (h : Teeth m r) : ∑ i : Fin m, jitter r i = 0 := by
  have e := Equiv.sum_comp (Fin.revPerm (n := m)) (jitter r)
  change ∑ i : Fin m, jitter r i.rev = _ at e
  simp only [h.jitter_rev, Finset.sum_neg_distrib] at e
  linarith

end Teeth

/-- Choose chunk index as coarse coordinate in flattened order. -/
def coarsen {n m : ℕ} (p : m ∣ n) : Fin n ≃ Fin m × Fin (n/m) :=
  (finCongr (Nat.mul_div_cancel' p).symm).trans finProdFinEquiv.symm

lemma coarsen_fst {n m : ℕ} (p : m ∣ n) (i : Fin n) :
    (coarsen p i).1.val = i.val / (n/m) := rfl

lemma flatten {n m} (p : m ∣ n) (i j) :
    ((coarsen p).symm (i,j)).val = j.val + (n/m) * i.val := rfl

lemma Teeth.jitter_coarsen {n m r} (h : Teeth m r) (p : m ∣ n) (i : Fin n) :
    jitter r (coarsen p i).1 = jitter r i := by
  have e : n/m * (m/r) = n/r := by
    rw [← Nat.mul_div_assoc _ h.2, Nat.div_mul_cancel p]
  unfold jitter center tooth
  rw [coarsen_fst, Nat.div_div_eq_div_mul, e]


private lemma moments (r : ℕ) (p : 0 < r) :
    ∑ i : Fin r, jitter r i ^ 2 = r * ((1 - (1/(r:ℝ))^2) / 3) := by
  let F : ℕ → ℝ := fun i => (2*i - r)^3 - 2*i
  have f (i : Fin r) : F (i+1) - F i = 6*(r:ℝ)^2 * (jitter r i)^2 := by
    have jr : (r:ℝ) * jitter r i = 2*i.val+1-r := by
      unfold jitter center toll tooth
      rw [Nat.div_self p, Nat.div_one, mul_sub, mul_one, mul_left_comm,
        mul_div_cancel₀ _ (by positivity : (r:ℝ) ≠ 0)]
      ring
    rw [mul_assoc, ← mul_pow, jr]
    unfold F
    push_cast
    ring
  have e := Finset.sum_range_sub F r
  rw [← Fin.sum_univ_eq_sum_range] at e
  simp_rw [f, ← Finset.mul_sum] at e
  apply mul_left_cancel₀ (by positivity : 6*(r:ℝ)^2 ≠ 0)
  rw [e]
  unfold F
  push_cast
  field_simp
  ring

lemma Teeth.jitter_sq {m r} (h : Teeth m r) :
    ∑ i : Fin m, jitter r i ^ 2 = m * ((1 - (1/(r:ℝ))^2) / 3) := by
  have hr : Teeth r r := ⟨h.pos, dvd_refl _⟩
  have e := (coarsen h.2).sum_comp (fun x => jitter r x.1 ^ 2)
  simp_rw [hr.jitter_coarsen, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, moments r h.pos] at e
  rw [e, ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel h.2]

end OAI.NumberTheory.RankCircuits.Prism
