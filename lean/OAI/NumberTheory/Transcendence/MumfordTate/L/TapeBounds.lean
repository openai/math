module

public import Mathlib.Analysis.Normed.Ring.Ultra
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Tape
public import OAI.NumberTheory.Transcendence.Shared.MatOp
public import OAI.NumberTheory.Transcendence.MatrixApprox.Basic

/-!
# Cost of jet programs

For the norm bounds here we use the supremum entry norm in ultrametric
spaces, and otherwise the ℓ∞ operator norm (max absolute row sum).
This convention makes rectangular multiplication always submultiplicative.
(The former is also an ℓ∞ operator norm, though not the one given by row
sums.)

`Paid b A` indicates the norm bound exp b in this convention.
There is no rank/dimension factor in the resulting tape bounds.

Logs natural throughout.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L

open Matrix MatrixApprox
open Real (exp)
open scoped Matrix.Norms.Operator Kronecker

variable {K U V W X Y : Type} [NormedField K]
  [Fintype U] [Fintype V] [Fintype W] [Fintype X] [Fintype Y]
  {a b : ℝ} {A B : Matrix U V K}

open Classical in
/-- Charge for adding two terms at the same cost bound. -/
def fee (K : Type) [NormedField K] : ℝ :=
  if IsUltrametricDist K then 0 else 1

theorem fee_free (K : Type) [NormedField K] [IsUltrametricDist K] : fee K = 0 :=
  ite_eq_left ‹_›

theorem fee_nonneg : 0 ≤ fee K := by unfold fee; split <;> norm_num
theorem fee_le : fee K ≤ 1 := by unfold fee; split <;> norm_num

open Classical in
def Paid (b : ℝ) (A : Matrix U V K) : Prop :=
  if IsUltrametricDist K then MatSmall b A else ‖A‖ ≤ exp b

namespace Paid

theorem ultra [h : IsUltrametricDist K] : Paid a A ↔ MatSmall a A := by
  rw [Paid, ite_eq_left h]

theorem arch (h : ¬ IsUltrametricDist K) : Paid a A ↔ ‖A‖ ≤ exp a := by
  rw [Paid, ite_eq_right h]

theorem mono (h : Paid a A) (hab : a ≤ b) : Paid b A := by
  unfold Paid at *
  split_ifs at h ⊢
  · exact h.mono hab
  · exact h.trans (Real.exp_le_exp.mpr hab)

theorem of_op (h : ‖A‖ ≤ exp a) : Paid a A := by
  unfold Paid
  split
  · exact MatSmall.of_op h
  · exact h

theorem small (h : Paid a A) : MatSmall a A := by
  unfold Paid at h
  split at h
  · exact h
  · exact MatSmall.of_op h

theorem op {A : Matrix U V ℂ} (h : Paid a A) : ‖A‖ ≤ exp a := by
  have hc : ¬ IsUltrametricDist ℂ := by
    intro
    have := IsUltrametricDist.norm_natCast_le_one ℂ 2
    norm_num at this
  exact (arch hc).mp h

theorem zero : Paid a (0 : Matrix U V K) :=
  of_op (by rw [norm_zero]; exact Real.exp_nonneg _)

theorem one [DecidableEq U] : Paid 0 (1 : Matrix U U K) :=
  of_op (by rw [Real.exp_zero]; exact opNorm_one_le)

theorem neg (h : Paid a A) : Paid a (-A) := by
  unfold Paid at *
  split_ifs at h ⊢
  · exact h.neg
  · rwa [norm_neg]

private theorem two_le_exp : 2 ≤ exp 1 := by
  simpa [one_add_one_eq_two] using Real.add_one_le_exp 1

theorem add (h : Paid a A) (k : Paid a B) : Paid (a + fee K) (A + B) := by
  unfold Paid fee at *
  split_ifs at h k ⊢
  · rw [add_zero]
    exact fun i j => (IsUltrametricDist.norm_add_le_max (A i j) (B i j)).trans
      (max_le (h i j) (k i j))
  · refine (norm_add_le ..).trans ((add_le_add h k).trans ?_)
    rw [Real.exp_add, ← mul_two]
    exact mul_le_mul_of_nonneg_left two_le_exp (Real.exp_nonneg _)

theorem sub (h : Paid a A) (k : Paid a B) : Paid (a + fee K) (A - B) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

theorem mul (h : Paid a A) {B : Matrix V W K} (k : Paid b B) : Paid (a + b) (A * B) := by
  unfold Paid at *
  split_ifs at h k ⊢
  · intro i j
    rw [Matrix.mul_apply]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_nonneg _)
      fun _ _ => norm_mul_le_exp (h ..) (k ..)
  · rw [Real.exp_add]
    exact (linfty_opNorm_mul ..).trans (mul_le_mul h k (norm_nonneg _) (Real.exp_nonneg _))

theorem kron (h : Paid a A) {B : Matrix X Y K} (k : Paid b B) :
    Paid (a + b) (A ⊗ₖ B) := by
  unfold Paid at *
  split_ifs at h k ⊢
  · exact fun _ _ => norm_mul_le_exp (h ..) (k ..)
  · rw [Real.exp_add]
    exact (opNorm_kronecker_le ..).trans (mul_le_mul h k (norm_nonneg _) (Real.exp_nonneg _))

theorem kron_one (h : Paid a A) (X : Type) [Fintype X] [DecidableEq X] :
    Paid a (A ⊗ₖ (1 : Matrix X X K)) := by
  simpa only [add_zero] using h.kron (one (U := X))

theorem submatrix (h : Paid a A) (u : X → U) {v : Y → V} (hv : Function.Injective v) :
    Paid a (A.submatrix u v) := by
  unfold Paid at *
  split_ifs at h ⊢
  · exact h.submatrix _ _
  · exact (opNorm_submatrix_le A u hv).trans h

theorem layout {U' : Type} [Fintype U']
    {A : Matrix (U' × U × V) (W × X × Y) K} (h : Paid a A) :
    Paid a (layout A) :=
  h.submatrix _ (Equiv.prodAssoc ..).injective

private theorem blocks_exp (n : ℕ) (a : ℝ) : n * exp a ≤ exp (a + n) := by
  rw [Real.exp_add, mul_comm]
  exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _)) (Real.exp_nonneg _)

theorem blocks {A : Matrix (U × X) (V × Y) K} (h : ∀ i j, Paid a (A.prodBlock i j)) :
    Paid (a + Fintype.card V * fee K) A := by
  unfold Paid fee at *
  split_ifs with hu
  · rw [mul_zero, add_zero]
    simp only [hu, ite_true] at h
    exact fun i j => h i.1 j.1 i.2 j.2
  · rw [mul_one]
    simp only [hu, ite_false] at h
    exact (opNorm_le_card_block (Real.exp_nonneg _) h).trans (blocks_exp ..)

theorem entries (h : MatSmall a A) : Paid (a + Fintype.card V * fee K) A := by
  unfold Paid fee
  split_ifs
  · rwa [mul_zero, add_zero]
  · rw [mul_one]
    exact h.op.trans (blocks_exp ..)

theorem steps {X : ℕ → Type} [∀ i, Fintype (X i)] [DecidableEq (X 0)]
    {A : ∀ i, Matrix (X (i + 1)) (X i) K} {n : ℕ}
    (h : ∀ i < n, Paid a (A i)) :
    Paid (a * n) (msteps A n) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, mul_zero, L.msteps]
    exact one
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, add_comm _ a, L.msteps]
    exact (h n (by omega)).mul (ih (fun i hi => h i (by omega)))

theorem conv (p q : ℕ) {F : Matrix Y X (PowerSeries K)}
    (h : ∀ i < p, Paid a (F.map (PowerSeries.coeff i))) :
    Paid (a + q * fee K) (conv p q F) := by
  rw [show (q : ℝ) = Fintype.card (Fin q) by rw [Fintype.card_fin]]
  refine blocks (fun i j => ?_)
  by_cases e : j.val ≤ i.val
  · rw [show (L.conv p q F).prodBlock i j = F.map (PowerSeries.coeff (i.val - j.val)) by
      ext; simp [L.conv, e]]
    exact h _ (by omega)
  · rw [show (L.conv p q F).prodBlock i j = 0 by ext; simp [L.conv, e]]
    exact zero

private theorem norm_choose (n k : ℕ) : ‖(n.choose k : K)‖ ≤ exp (n * fee K) := by
  unfold fee
  split
  · rw [mul_zero, Real.exp_zero]
    exact IsUltrametricDist.norm_natCast_le_one ..
  rw [Real.exp_nat_mul]
  have h := Nat.norm_cast_le (α := K) (n.choose k)
  rw [norm_one, mul_one] at h
  exact h.trans <|
    (show (n.choose k : ℝ) ≤ 2 ^ n by exact_mod_cast Nat.choose_le_two_pow ..).trans <|
      pow_le_pow_left₀ (by norm_num) two_le_exp n

theorem shiftMatrix (p q : ℕ) {x : K} (ha : 0 ≤ a) (hx : ‖x‖ ≤ exp a) :
    Paid (q * (2 * fee K + a)) (shiftMatrix p q x) := by
  rw [show (q : ℝ) * (2 * fee K + a) =
      q * fee K + q * a + Fintype.card (Fin q) * fee K by rw [Fintype.card_fin]; ring]
  refine entries (fun i j => norm_mul_le_exp ?_ ?_)
  · exact (norm_choose ..).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr j.isLt.le) fee_nonneg))
  rw [norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) hx _).trans (by
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) ha))

theorem trim (p q : ℕ) {x : K} (ha : 0 ≤ a) (hx : ‖x‖ ≤ exp a) :
    Paid ((p + (q : ℝ)) * (2 * fee K + a)) (trim p q x) := by
  rw [add_mul]
  exact (shiftMatrix p p ha (x := -x) (by rwa [norm_neg])).mul (shiftMatrix p q ha hx)

end Paid

namespace Tape

variable {H : ℝ}

theorem shifts_paid (t : Tape K) (m i j : ℕ)
    (h : ∀ k < j, Paid a
      (trim (t.len m k) (t.len m (k + 1)) (t.center i k))) :
    Paid (j * a) (t.shifts m i j) := by
  induction j with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact Paid.one
  | succ j ih =>
    rw [Nat.cast_succ, add_mul, one_mul, shifts]
    exact (ih (fun k hk => h k (by omega))).mul (h _ (by omega))

theorem sandwich_paid [DecidableEq Y] (t : Tape K) (m i : ℕ)
    (F : Matrix Y X (PowerSeries K))
    (h : Paid a (t.shifts m i t.depth))
    (k : ∀ j < t.len m t.depth, Paid b (F.map (PowerSeries.coeff j))) :
    Paid (a + (b + m * fee K)) (t.sandwich m i F) :=
  (h.kron_one Y).mul (Paid.conv _ _ k)

/-- Depth and size bounds, center cost. -/
structure Budget (t : Tape K) (q : ℕ) (H a : ℝ) : Prop where
  min : 1 ≤ H
  depth_le : t.depth ≤ H
  size_le : ∀ j < t.depth, t.size j ≤ H
  nonneg : 0 ≤ a
  centers : ∀ i < q, ∀ j < t.depth, ‖t.center i j‖ ≤ exp a

namespace Budget

variable {t : Tape K} {q : ℕ} (h : t.Budget q H a)
include h

theorem len (m : ℕ) {j : ℕ} (hj : j ≤ t.depth) : t.len m j ≤ H * m := by
  cases j with
  | zero => simpa using mul_le_mul_of_nonneg_right h.min (Nat.cast_nonneg m)
  | succ j =>
    rw [len_succ, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (h.size_le j hj) (Nat.cast_nonneg _)

theorem trim (m : ℕ) {i j : ℕ} (hi : i < q) (hj : j < t.depth) :
    Paid (2 * (H * m) * (2 * fee K + a))
      (trim (t.len m j) (t.len m (j + 1)) (t.center i j)) := by
  refine (Paid.trim _ _ h.nonneg (h.centers i hi j hj)).mono ?_
  rw [two_mul (H * _)]
  exact mul_le_mul_of_nonneg_right
    (add_le_add (h.len _ hj.le) (h.len _ hj))
    (add_nonneg (mul_nonneg (by norm_num) fee_nonneg) h.nonneg)

theorem shifts (m : ℕ) {i j : ℕ} (hi : i < q) (hj : j ≤ t.depth) :
    Paid (2 * H ^ 2 * m * (2 * fee K + a))
      (t.shifts m i j) := by
  refine (t.shifts_paid m i j (fun k hk => h.trim m hi (hk.trans_le hj))).mono ?_
  rw [show 2 * H ^ 2 * m * (2 * fee K + a) =
      H * (2 * (H * m) * (2 * fee K + a)) by ring]
  apply mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hj).trans h.depth_le)
  have hH := zero_le_one.trans h.min
  exact mul_nonneg (by positivity)
    (add_nonneg (mul_nonneg (by norm_num) fee_nonneg) h.nonneg)

theorem sandwich [DecidableEq Y] (m : ℕ) {i : ℕ} (hi : i < q)
    (F : Matrix Y X (PowerSeries K))
    (k : ∀ j < t.len m t.depth, Paid b (F.map (PowerSeries.coeff j))) :
    Paid (2 * H ^ 2 * m * (2 * fee K + a) + (b + m * fee K)) (t.sandwich m i F) :=
  t.sandwich_paid _ _ F (h.shifts m hi le_rfl) k

variable {S M : ℕ → Type} [∀ i, Fintype (S i)] [∀ i, Fintype (M i)]
  [∀ i, DecidableEq (S i)] [∀ i, DecidableEq (M i)]

theorem gate (m : ℕ) (F : Steps S M (PowerSeries K))
    (k : ∀ i < q, ∀ j < t.len m t.depth, Paid b ((F i).map (PowerSeries.coeff j))) :
    Paid ((2 * H ^ 2 * m * (2 * fee K + a) + (b + m * fee K)) * q)
      (t.gate m q F) :=
  Paid.layout (A := t.exec m q (V := fun i => S i × M i) F)
    (Paid.steps (X := fun i => Fin m × S i × M i)
      (fun i hi => h.sandwich m hi (F i) (k i hi)))

/-- In the ultrametric case, entrywise bound charging only stations
and centers. -/
theorem finite_gate [IsUltrametricDist K]
    (m : ℕ) (F : Steps S M (PowerSeries K))
    (k : ∀ i < q, ∀ a b' j, ‖PowerSeries.coeff j (F i a b')‖ ≤ exp b) :
    MatSmall ((2 * H ^ 2 * m * a + b) * q) (t.gate m q F) := by
  simpa [fee_free] using
    (h.gate m F (b := b)
      (fun i hi j _ => Paid.ultra.mpr (fun a b => k i hi a b j))).small

end Budget
end Tape

end OAI.NumberTheory.Transcendence.MumfordTate.L
