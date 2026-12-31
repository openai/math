module

public import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Backward score diagnostic

Finite CAT(0) calculation detecting the incompatibility between Echo's
mild and audible phases. `tail` is the right-nested sum of unit scores
of later rows. The per-row reading `diag` tests that adding the current
row's contribution to the unit reading's should not exceed the joint reading's in the relevant
pairing. We orient signs so audible phases yield low readings.

This avoids the center/proxy optimization of the manuscript.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Meter

set_option autoImplicit false

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable {n : ℕ}

def tail (s : Fin n → Score2 L) : Fin (n+1) → Score2 L :=
  Fin.reverseInduction 0 fun i b => s i + b

/-- Diagnostic: row readings s, unit u, joint j. -/
def diag (s : Fin n → Score2 L) (u j : Score2 L) (i : Fin n) : ℝ :=
  let b := tail s i.succ
  pairing (s i) b + pairing u b - pairing j b

lemma add_energy (x y : Score2 L) :
    dist (x + y) 0 ^ 2 = dist x 0 ^ 2 + dist y 0 ^ 2 + 2 * pairing x y := by
  simp only [← pairing_self, Score2.pairing_eq]
  exact Score.add_pair_self x.l2 y.l2

lemma superadd (x y z : Score2 L) :
    pairing x z + pairing y z ≤ pairing (x + y) z := by
  simp only [Score2.pairing_eq]
  exact Score.pair_add_le x.l2 y.l2 z.l2

lemma add_size (x y : Score2 L) :
    dist (x + y) 0 ≤ dist x 0 + dist y 0 := by
  rw [← sq_le_sq₀ dist_nonneg (by positivity), add_energy]
  linarith [(le_abs_self _).trans (abs_pairing_le x y)]

variable (s : Fin n → Score2 L)

lemma last : tail s (Fin.last _) = 0 := by simp [tail]

lemma step (i : Fin n) : tail s i.castSucc = s i + tail s i.succ := by simp [tail]

variable (unit : ∀ i, dist (s i) 0 = 1)

lemma test (z : Score2 L) (a : ℝ) (h : ∀ i, a ≤ pairing (s i) z)
    (i : Fin (n+1)) :
    (n - (i.val : ℝ)) * a ≤ pairing (tail s i) z := by
  induction i using Fin.reverseInduction with
  | last => simp [last, zero_pairing]
  | cast i ih =>
    rw [step]
    apply le_trans _ (superadd _ _ _)
    simp only [Fin.val_castSucc]
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one] at ih
    linarith [h i]

include unit

lemma size (i : Fin (n+1)) :
    dist (tail s i) 0 ≤ n := by
  apply le_trans (b := (n:ℝ) - i.val) _ (sub_le_self _ (by positivity))
  induction i using Fin.reverseInduction with
  | last => simp [last]
  | cast i ih =>
    rw [step]
    apply (add_size ..).trans
    rw [unit, Fin.val_castSucc]
    push_cast [Fin.val_succ] at ih
    linarith

lemma energy :
    dist (tail s 0) 0 ^ 2 =
      n + 2 * ∑ i, pairing (s i) (tail s i.succ) := by
  let e := fun i => dist (tail s i) 0 ^ 2
  have he (i : Fin n) : e i.castSucc = 1 + 2 * pairing (s i) (tail s i.succ) + e i.succ := by
    unfold e
    rw [step, add_energy, unit]
    ring
  have hz : e (Fin.last n) = 0 := by simp [e,last]
  have := (Fin.sum_univ_succ e).symm.trans (Fin.sum_univ_castSucc e)
  simpa [hz, he, Finset.sum_add_distrib, ← Finset.mul_sum] using this

def slack (n : ℕ) : ℝ := 1 / (8 * ((n:ℝ)+1))

omit unit in
lemma slack_pos (n : ℕ) : 0 < slack n := by unfold slack; positivity

/-- Mild behavior: low energy full reading f, correlated with every row.
And u=j+c with c nearly nonnegative against every row.
Then diagnostics collectively have strictly positive signal. -/
lemma start (f c u j : Score2 L)
    (small : dist f 0 ^ 2 ≤ n / 2) (fit : ∀ i, 1 ≤ pairing (s i) f)
    (off : ∀ i, -slack n ≤ pairing (s i) c)
    (split : u = j + c) :
    n / 8 ≤ ∑ i, diag s u j i := by
  subst u
  have h := test s f 1 fit 0
  simp only [Fin.val_zero, Nat.cast_zero, sub_zero, mul_one] at h
  have e := sq_nonneg (dist (tail s 0) f)
  rw [dist_sq_eq, energy s unit] at e
  have each (i : Fin n) : pairing (s i) (tail s i.succ) - 1/8 ≤ diag s (j+c) j i := by
    have p : - (1/8 : ℝ) ≤ pairing c (tail s i.succ) := by
      rw [pairing_comm]
      apply le_trans _ (test s c _ off _)
      unfold slack
      field_simp
      linarith [show 0 ≤ (i.succ.val : ℝ) by positivity]
    unfold diag
    linarith [superadd j c (tail s i.succ)]
  apply le_trans _ (Finset.sum_le_sum (fun i _ => each i))
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

omit unit

/-- Tolerance gets tighter at later rows. -/
def tol (n : ℕ) : ℕ → ℝ
  | 0 => 1 / (32 * ((n:ℝ)+1))
  | i+1 => min (tol n i) (tol n i ^ 2 / (4 * ((n:ℝ)+1)))

lemma tol_pos (n i : ℕ) : 0 < tol n i := by
  induction i with
  | zero => rw [tol]; positivity
  | succ i ih => rw [tol]; positivity

lemma tol_anti (n : ℕ) : Antitone (tol n) :=
  antitone_nat_of_succ_le (fun _ => min_le_left ..)

variable (g : Score2 L → Score2 L)
    (mono : ∀ x y, pairing x y ≤ pairing (g x) (g y))
    (norm : ∀ x, dist (g x) 0 = dist x 0)

include mono norm

lemma fix_add (i : ℕ) {x y : Score2 L}
    (hx : dist x (g x) ≤ tol n (i+1))
    (hy : dist y (g y) ≤ tol n (i+1))
    (hs : dist (x+y) 0 ≤ n) :
    dist (x+y) (g (x+y)) ≤ tol n i := by
  let b := x+y
  have z : dist b 0 ^ 2 ≤ pairing x b + pairing y b := by
    rw [add_energy, ← pairing_self, ← pairing_self, pairing_comm x b, pairing_comm y b]
    linarith [superadd x y x, superadd x y y, pairing_comm x y]
  have p w (h : dist w (g w) ≤ tol n (i+1)) :
      pairing w b ≤ pairing w (g b) + tol n (i+1) * (n+1) := by
    apply (mono w b).trans
    rw [← sub_le_iff_le_add']
    apply ((le_abs_self _).trans (abs_pairing_sub_le ..)).trans
    rw [norm, dist_comm (g w)]
    exact mul_le_mul h (hs.trans (le_add_of_nonneg_right zero_le_one))
      dist_nonneg (tol_pos ..).le
  have t : tol n (i+1) ≤ tol n i ^ 2 / (4 * ((n:ℝ)+1)) := min_le_right ..
  rw [le_div_iff₀ (by positivity)] at t
  rw [← sq_le_sq₀ dist_nonneg (tol_pos ..).le, dist_sq_eq, norm]
  linarith [p x hx, p y hy, superadd x y (g b)]

include unit

lemma fix_tail (i : Fin (n+1))
    (far : ∀ k : Fin n, i.val ≤ k.val → dist (s k) (g (s k)) ≤ tol n n) :
    dist (tail s i) (g (tail s i)) ≤ tol n i := by
  induction i using Fin.reverseInduction with
  | last =>
    rw [last, dist_comm, norm, dist_self]
    exact (tol_pos ..).le
  | cast i ih =>
    rw [step]
    apply fix_add g mono norm
    · exact (far i le_rfl).trans (tol_anti n i.isLt)
    · exact ih (fun k h => far k (le_of_lt h))
    · rw [← step]
      exact size s unit _

/-- Audible phase for a row: grading essentially fixes the later rows,
but the graded current row is a transverse partner of u giving joint j. -/
lemma finish (u j : Score2 L) (i : Fin n)
    (far : ∀ k : Fin n, i < k → dist (s k) (g (s k)) ≤ tol n n)
    (meet : dist (g (s i)+u) j ≤ tol n n) :
    diag s u j i ≤ 1 / 32 := by
  let b := tail s i.succ
  have t : pairing (s i) b ≤ pairing (g (s i)) b + tol n 0 := by
    rw [pairing_comm, pairing_comm (g _)]
    apply (mono ..).trans
    rw [← sub_le_iff_le_add']
    apply ((le_abs_self _).trans (abs_pairing_sub_le ..)).trans
    rw [norm, unit, mul_one, dist_comm]
    exact (fix_tail s unit g mono norm i.succ far).trans (tol_anti n (Nat.zero_le _))
  have l := ((le_abs_self _).trans (abs_pairing_sub_le (g (s i)+u) j b)).trans
    (mul_le_mul (meet.trans (tol_anti n (Nat.zero_le _))) (size s unit _) dist_nonneg (tol_pos ..).le)
  have e : (1:ℝ) / 32 = tol n 0 * (n+1) := by rw [tol]; field_simp
  unfold diag
  rw [e]
  linarith [superadd (g (s i)) u b]

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Meter
