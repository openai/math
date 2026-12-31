module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Rate
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Discrete equilibrium matrix

Matrix and masses of P8 `lem:infinity-equilibrium` (there attributed
to Chenevier). We give an elementary recurrence argument: transport
mass from grid size k+1 to k+2 as in a Pólya urn, and express each
transported potential by the old potentials at the same and an adjacent
node, using the digamma recurrence. Negative definiteness on the
mass-zero hyperplane follows here by taking consecutive differences
on both sides (the negative of the resulting matrix is diagonally
dominant). We use integral masses to build test direct sums later.

This file is entirely discrete; off-grid inequality and connection to
gamma costs come later.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

lemma rate_zero (b : Bool) : rate 0 b = 0 := by simp [rate]

lemma rate_succ (k : ℕ) (b : Bool) :
    rate (k+1) b = rate k b + 1 / ((k : ℝ) + if b then 1 else 1/2) :=
  Finset.sum_range_succ ..

namespace Grid

variable {k : ℕ}

/-- Integral mass, symmetric under reversal. -/
def mass (i : Fin (k+1)) : ℕ :=
  Nat.centralBinom i * Nat.centralBinom i.rev

/-- Matrix, as a function of difference. -/
def entry (d : ℤ) : ℝ := rate d.natAbs false

lemma mass_pos (i : Fin (k+1)) : 0 < mass i :=
  Nat.mul_pos (Nat.centralBinom_pos _) (Nat.centralBinom_pos _)

lemma mass_rev (i : Fin (k+1)) : mass i.rev = mass i := by
  simp [mass, Nat.mul_comm]

lemma add_rev (i : Fin (k+1)) : i.val + i.rev.val = k := by
  change _ + (k+1 - (i.val + 1)) = k
  omega

private lemma mass_up (i : Fin (k+1)) :
    (i.succ : ℕ) * (mass i.succ : ℝ) =
      4 * (mass i : ℝ) * ((i : ℕ) + 1/2 : ℝ) := by
  unfold mass
  rw [Fin.rev_succ, ← Nat.cast_mul, ← Nat.mul_assoc, Fin.val_succ,
    Nat.succ_mul_centralBinom_succ, Fin.val_castSucc]
  push_cast
  ring

private lemma mass_stay (i : Fin (k+1)) :
    (i.castSucc.rev : ℕ) * (mass i.castSucc : ℝ) =
      4 * (mass i : ℝ) * ((i.rev : ℕ) + 1/2 : ℝ) := by
  rw [← mass_rev i.castSucc, Fin.rev_castSucc, mass_up, mass_rev]

/-- Urn transport, written as drift from staying in place. -/
lemma transport (f : Fin (k+2) → ℝ) :
    ((k : ℝ)+1) * ∑ i, mass i * f i =
      4 * ∑ j : Fin (k+1), mass j *
        (((k : ℝ)+1)*f j.castSucc + ((j : ℕ) + 1/2 : ℝ)*(f j.succ - f j.castSucc)) := by
  calc
    _ = (∑ i, (i.val : ℝ) * mass i * f i) +
        (∑ i, (i.rev.val : ℝ) * mass i * f i) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← add_mul, ← add_mul, ← Nat.cast_add, add_rev, Nat.cast_add, Nat.cast_one, mul_assoc]
    _ = _ := by
      rw [Fin.sum_univ_succ,
        Fin.sum_univ_castSucc (fun i => (i.rev.val : ℝ) * mass i * f i),
        Fin.rev_last, Fin.val_zero, Nat.cast_zero]
      simp only [zero_mul, zero_add, add_zero]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [mass_up, mass_stay]
      have e : (i.rev.val : ℝ) = k - (i.val : ℝ) :=
        eq_sub_of_add_eq' (by exact_mod_cast add_rev i)
      rw [e]
      ring

lemma sum_mass (k : ℕ) : ∑ i : Fin (k+1), mass i = 4^k := by
  suffices h : ∑ i : Fin (k+1), (mass i : ℝ) = 4^k by exact_mod_cast h
  induction k with
  | zero => simp [mass]
  | succ k ih =>
    apply mul_left_cancel₀ (show (k : ℝ)+1 ≠ 0 by positivity)
    have h := transport (k := k) (fun _ => 1)
    simp only [mul_one, sub_self, mul_zero, add_zero, ← Finset.sum_mul] at h
    rw [h, ih, pow_succ]
    ring

lemma entry_neg (d : ℤ) : entry (-d) = entry d := by simp [entry]

lemma entry_comm (a b : ℤ) : entry (a-b) = entry (b-a) := by
  rw [← entry_neg, neg_sub]

lemma entry_zero : entry 0 = 0 := rate_zero _

lemma entry_nat (n : ℕ) : entry n = rate n false := by simp [entry]

lemma entry_nat_step (n : ℕ) :
    entry ((n : ℤ)+1) - entry n = 1 / ((n : ℝ)+1/2) := by
  rw [← Nat.cast_succ, entry_nat, entry_nat, rate_succ, add_sub_cancel_left]
  rfl

lemma entry_step (d : ℤ) :
    ((d : ℝ)+1/2) * (entry (d+1) - entry d) = 1 := by
  cases d with
  | ofNat n =>
    change (((n : ℤ) : ℝ)+_) * (entry ((n : ℤ)+1) - entry n) = _
    rw [entry_nat_step, Int.cast_natCast, mul_one_div_cancel (by positivity)]
  | negSucc n =>
    have h : Int.negSucc n = -((n : ℤ)+1) := by omega
    rw [h, show -((n : ℤ)+1)+1 = -(n : ℤ) by ring, entry_neg, entry_neg, ← neg_sub,
      entry_nat_step]
    push_cast
    rw [show -((n : ℝ)+1)+1/2 = -((n : ℝ)+1/2) by ring, neg_mul_neg,
      mul_one_div_cancel (by positivity)]

def potential (k : ℕ) (d : ℤ) : ℝ :=
  ∑ i : Fin (k+1), mass i * entry ((i.val : ℤ) - d)

lemma potential_rev (k : ℕ) (d : ℤ) :
    potential k (k-d) = potential k d := by
  unfold potential
  rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin (k+1) => mass i * entry ((i.val : ℤ)-(k-d)))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  change (mass i.rev : ℝ) * entry ((i.rev.val : ℤ) - _) = _
  rw [mass_rev,
    show (i.rev.val : ℤ) - (k-d) = d - i.val by have := add_rev i; omega,
    entry_comm]

lemma potential_step (k : ℕ) (d : ℤ) :
    (k+1 : ℝ)*potential (k+1) d =
      4 * (((k : ℝ)+1)*potential k d + 4^k + d*(potential k (d-1)-potential k d)) := by
  unfold potential
  have sm : ∑ i : Fin (k+1), (mass i : ℝ) = 4^k := by exact_mod_cast sum_mass k
  rw [transport (fun i => entry ((i.val : ℤ)-d)), ← sm,
    ← Finset.sum_sub_distrib, Finset.mul_sum _ _ ((k : ℝ)+1), Finset.mul_sum _ _ (d : ℝ),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one,
    show (i.val : ℤ) + 1 - d = i.val - d + 1 by ring,
    show (i.val : ℤ) - (d - 1) = i.val - d + 1 by ring]
  have h := entry_step ((i.val : ℤ)-d)
  push_cast at h
  linear_combination (mass i : ℝ) * h

/-- Constant potential on the whole grid; the value is harmonic. -/
lemma equilibrium (k : ℕ) {d : ℤ} (h₀ : 0 ≤ d) (h : d ≤ k) :
    potential k d = 4^k * rate k true := by
  induction k generalizing d with
  | zero =>
    obtain rfl : d = 0 := by omega
    simp [potential, entry_zero, rate_zero]
  | succ k ih =>
    have aux (x : ℤ) (hx₀ : 0 ≤ x) (hx : x ≤ k) :
        potential (k+1) x = 4^(k+1) * rate (k+1) true := by
      have e : (x : ℝ)*(potential k (x-1)-potential k x) = 0 := by
        rcases hx₀.eq_or_lt with rfl|h'
        · simp
        rw [ih hx₀ hx, ih (by omega : 0 ≤ x-1) (by omega), sub_self, mul_zero]
      have ne : (k : ℝ)+1 ≠ 0 := by positivity
      apply mul_left_cancel₀ ne
      rw [potential_step, e, ih hx₀ hx, pow_succ, rate_succ, ite_eq_left rfl]
      linear_combination -(4^k * 4) * mul_one_div_cancel ne
    by_cases h' : d ≤ k
    · exact aux d h₀ h'
    rw [← potential_rev]
    exact aux _ (by omega) (by omega)

/-! ## Strict negative type -/

private def slope (d : ℤ) : ℝ := entry (d+1) - entry d

private lemma slope_eq (d : ℤ) : slope d = 1 / ((d : ℝ)+1/2) := by
  have h : (d : ℝ)+1/2 ≠ 0 := by
    intro h
    have e := entry_step d
    rw [h, zero_mul] at e
    exact zero_ne_one e
  rw [eq_div_iff h, mul_comm]
  exact entry_step d

private def kernel (i j : Fin k) : ℝ :=
  slope ((i.val : ℤ)-j.val) - slope ((i.val : ℤ)-(j.val+1))

private lemma kernel_eq (i j : Fin k) :
    kernel i j = entry ((i.val : ℤ)+1-j.val) - entry ((i.val : ℤ)-j.val) -
      (entry ((i.val : ℤ)+1-(j.val+1)) - entry ((i.val : ℤ)-(j.val+1))) := by
  unfold kernel slope
  ring_nf

private lemma kernel_symm (i j : Fin k) : kernel i j = kernel j i := by
  rw [kernel_eq, kernel_eq]
  rw [entry_comm ((i.val : ℤ)+1) j.val, entry_comm i.val j.val,
    entry_comm ((i.val : ℤ)+1) (j.val+1), entry_comm i.val (j.val+1)]
  ring

private lemma kernel_neg (i j : Fin k) (h : i ≠ j) : kernel i j < 0 := by
  have aux (i j : Fin k) (h : j < i) : kernel i j < 0 := by
    have h' : (j.val : ℝ)+1 ≤ i.val := by exact_mod_cast (show j.val + 1 ≤ i.val from h)
    rw [kernel, sub_neg, slope_eq, slope_eq]
    push_cast
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  rcases lt_or_gt_of_ne h with h|h
  · rw [kernel_symm]; exact aux _ _ h
  · exact aux _ _ h

private lemma telescope (f : Fin (k+1) → ℝ) :
    ∑ j : Fin k, (f j.castSucc - f j.succ) = f 0 - f (Fin.last _) := by
  rw [Finset.sum_sub_distrib]
  linear_combination Fin.sum_univ_succ f - Fin.sum_univ_castSucc f

private lemma sum_kernel_pos (i : Fin k) : 0 < ∑ j, kernel i j := by
  have e := telescope (k := k) (fun j => slope ((i.val : ℤ)-j.val))
  simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_zero, Fin.val_last, Nat.cast_zero,
    Nat.cast_add, Nat.cast_one, sub_zero] at e
  unfold kernel
  rw [e, slope_eq, slope_eq]
  have h : (i.val : ℝ)+1 ≤ k := by exact_mod_cast i.isLt
  push_cast
  exact sub_pos.mpr (lt_trans (one_div_neg.mpr (by linarith)) (by positivity))

private lemma kernel_rigid (z : Fin k → ℝ)
    (h : ∑ i, ∑ j, z i * (z j * kernel i j) ≤ 0) (i : Fin k) : z i = 0 := by
  by_contra ne
  have pos : 0 < ∑ i, ∑ j, z i ^ 2 * kernel i j := by
    simp only [← Finset.mul_sum]
    exact Finset.sum_pos'
      (fun i _ => mul_nonneg (sq_nonneg _) (sum_kernel_pos i).le)
      ⟨i, Finset.mem_univ _, mul_pos (sq_pos_of_ne_zero ne) (sum_kernel_pos i)⟩
  have pos' : 0 < ∑ i, ∑ j, z j ^ 2 * kernel j i := by rw [Finset.sum_comm]; exact pos
  apply (add_pos pos pos').not_ge
  refine le_trans ?_ (add_nonpos h h)
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun j _ => ?_)
  have hk : (z i-z j)^2 * kernel i j ≤ 0 := by
    by_cases hij : i = j
    · simp [hij]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (kernel_neg _ _ hij).le
  rw [kernel_symm j i]
  linear_combination hk

private lemma parts (x : Fin (k+1) → ℝ) (hx : ∑ i, x i = 0) :
    ∃ z : Fin k → ℝ, ∀ f : Fin (k+1) → ℝ,
      ∑ i, x i * f i = ∑ i, z i * (f i.castSucc - f i.succ) := by
  let p : Fin (k+1) → ℝ := Fin.induction (x 0) (fun i a => a + x i.succ)
  have p0 : p 0 = x 0 := Fin.induction_zero ..
  have xs (i : Fin k) : x i.succ = p i.succ - p i.castSucc := by
    have ps : p i.succ = p i.castSucc + x i.succ := Fin.induction_succ ..
    rw [ps, add_sub_cancel_left]
  have aux (f : Fin (k+1) → ℝ) :
      ∑ i, x i * f i =
        (∑ i : Fin k, p i.castSucc * (f i.castSucc - f i.succ)) +
          p (Fin.last k) * f (Fin.last k) := by
    rw [Fin.sum_univ_succ, ← p0]
    have e := telescope (fun i => p i * f i)
    rw [Finset.sum_sub_distrib] at e
    simp only [xs, sub_mul, Finset.sum_sub_distrib, mul_sub]
    linear_combination -e
  have last : p (Fin.last k) = 0 := by
    simpa [hx] using (aux (fun _ => 1)).symm
  exact ⟨fun i => p i.castSucc, fun f => by rw [aux, last, zero_mul, add_zero]⟩

/-- Strict negative definiteness on the sum-zero subspace. -/
lemma rigid (x : Fin (k+1) → ℝ) (hx : ∑ i, x i = 0)
    (h : 0 ≤ ∑ i, x i * ∑ j, x j * entry ((i.val : ℤ)-j.val)) (i : Fin (k+1)) :
    x i = 0 := by
  obtain ⟨z,hz⟩ := parts x hx
  have ze : ∀ j, z j = 0 := by
    rw [hz (fun i => ∑ j, x j * entry ((i.val : ℤ)-j.val))] at h
    apply kernel_rigid
    rw [← neg_nonneg, ← Finset.sum_neg_distrib]
    refine h.trans_eq (Finset.sum_congr rfl fun a _ => ?_)
    rw [hz (fun j => entry ((a.castSucc.val : ℤ)-j.val)),
      hz (fun j => entry ((a.succ.val : ℤ)-j.val)), ← Finset.sum_sub_distrib,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    simp only [kernel_eq, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    ring
  simpa [ze] using hz (fun j => if j = i then 1 else 0)

end Grid
end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
