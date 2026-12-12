module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Stable
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import OAI.NumberTheory.Transcendence.IteratedPeriods.MonodromyBoundary

/-!
Auxiliary calculations for the canonical-extension supplement.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open scoped Topology Matrix.Norms.Elementwise
open Matrix Filter Monodromy

namespace Canonical

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Frequencies on the cyclic cover, in a chosen band. -/
def phase (d : ℕ) (r : ℤ) (i : Fin d) (z : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * z * ((r:ℂ) + i.val) / d)

def root (d : ℕ) (r : ℤ) (i : Fin d) : ℂ := phase d r i 1

def ζ (d : ℕ) : ℂ := Complex.exp (2 * Real.pi * Complex.I / d)

section
variable {d : ℕ}

lemma phase_add (r : ℤ) (i : Fin d) (x y : ℂ) :
    phase d r i (x+y) = phase d r i x * phase d r i y := by
  simp only [phase, ←Complex.exp_add]; congr 1; ring

lemma phase_qCover (r : ℤ) (i : Fin d) (z : ℂ) :
    phase d r i z = qCover d z ^ r * qCover d z ^ i.val := by
  unfold phase qCover Function.Periodic.qParam
  push_cast
  rw [←Complex.exp_int_mul, ←Complex.exp_nat_mul, ←Complex.exp_add]
  congr 1; ring

lemma root_ne (r : ℤ) (i : Fin d) : root d r i ≠ 0 := Complex.exp_ne_zero _

lemma root_eq (r : ℤ) (i : Fin d) :
    root d r i = ζ d ^ r * ζ d ^ i.val := by
  simpa [root,qCover, Function.Periodic.qParam, ζ] using phase_qCover r i 1

lemma primitive (hd : 0 < d) : IsPrimitiveRoot (ζ d) d :=
  Complex.isPrimitiveRoot_exp d hd.ne'

lemma ζ_ne : ζ d ≠ 0 := Complex.exp_ne_zero _

lemma root_pow (hd : 0 < d) (r : ℤ) (i : Fin d) : root d r i ^ d = 1 := by
  have h₁ : (ζ d ^ r)^d = 1 := by
    rw [←zpow_natCast, ←_root_.zpow_mul, mul_comm, _root_.zpow_mul, zpow_natCast,
      (primitive hd).pow_eq_one, _root_.one_zpow]
  rw [root_eq, mul_pow, h₁, pow_right_comm, (primitive hd).pow_eq_one, one_pow, mul_one]

lemma root_inj (hd : 0 < d) (r : ℤ) : Function.Injective (root d r) := by
  intro i j h
  rw [root_eq,root_eq] at h
  replace h := mul_left_cancel₀ (zpow_ne_zero _ ζ_ne) h
  exact Fin.ext ((primitive hd).pow_inj i.isLt j.isLt h)

lemma inv_sum (hd : 0 < d) (r : ℤ) {k : ℕ} (hk : k < d) (h : k ≠ 0) :
    ∑ i : Fin d, (root d r i)⁻¹ ^ k = 0 := by
  have rw1 (i : Fin d) :
      (root d r i)⁻¹ ^ k = (ζ d ^ r)⁻¹ ^ k * (ζ d ^ k)⁻¹ ^ i.val := by
    rw [root_eq, mul_inv, mul_pow, inv_pow (_ ^ i.val), pow_right_comm (ζ d) i.val k,
      inv_pow (_ ^ k)]
  simp_rw [rw1]
  rw [←Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => (ζ d ^ k)⁻¹ ^ i),
    geom_sum_eq (inv_ne_one.mpr ((primitive hd).pow_ne_one_of_pos_of_lt h hk)),
    inv_pow (ζ d ^ k), pow_right_comm, (primitive hd).pow_eq_one, one_pow, inv_one,
    sub_self, zero_div, mul_zero]
end

/-- Projector for eigenvalue `root d r i` when S has order dividing d. -/
def proj (S : Matrix n n ℂ) (d : ℕ) (r : ℤ) (i : Fin d) : Matrix n n ℂ :=
  (d : ℂ)⁻¹ • ∑ k ∈ Finset.range d, (root d r i)⁻¹ ^ k • S ^ k

/-- The semisimple twisting matrix. -/
def twist (S : Matrix n n ℂ) (d : ℕ) (r : ℤ) (z : ℂ) : Matrix n n ℂ :=
  ∑ i : Fin d, phase d r i z • proj S d r i

variable {d : ℕ} {S : Matrix n n ℂ}

lemma sum_proj (hd : 0 < d) (r : ℤ) : ∑ i, proj S d r i = 1 := by
  unfold proj
  rw [ ←Finset.smul_sum, Finset.sum_comm, Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.mpr hd)]
  · simpa [Finset.sum_const, ←Nat.cast_smul_eq_nsmul ℂ] using
      inv_smul_smul₀ (show (d:ℂ) ≠ 0 by exact_mod_cast hd.ne') (1 : Matrix n n ℂ)
  intro b hb hb₀
  rw [←Finset.sum_smul, inv_sum hd r (Finset.mem_range.mp hb) hb₀, zero_smul]

lemma commute_proj (r : ℤ) (i : Fin d) {A : Matrix n n ℂ} (h : Commute A S) :
    Commute A (proj S d r i) :=
  (Commute.sum_right _ _ _ (fun _ _ => (h.pow_right _).smul_right _)).smul_right _

lemma mul_proj (hd : 0 < d) (hs : S ^ d = 1) (r : ℤ) (i : Fin d) :
    S * proj S d r i = root d r i • proj S d r i := by
  have h := mul_geom_sum ((root d r i)⁻¹ • S) d
  rw [smul_pow, hs, inv_pow, root_pow hd, inv_one, one_smul, sub_self,
    sub_mul, one_mul, sub_eq_zero, smul_mul_assoc] at h
  simp_rw [smul_pow] at h
  unfold proj
  rw [mul_smul_comm, smul_comm (root d r i)]
  conv_rhs => rw [←h, smul_inv_smul₀ (root_ne _ _)]

lemma proj_zero (hd : 0 < d) (hs : S ^ d = 1) (r : ℤ) {i j : Fin d} (ne : i ≠ j) :
    proj S d r i * proj S d r j = 0 := by
  have h : (root d r i - root d r j) • (proj S d r i * proj S d r j) = 0 := by
    rw [sub_smul, sub_eq_zero, ←smul_mul_assoc, ←mul_smul_comm, ←mul_proj hd hs,
      ←mul_proj hd hs, (commute_proj _ _ (Commute.refl S)).eq, mul_assoc]
  exact (smul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr fun e => ne (root_inj hd r e))

lemma proj_idem (hd : 0 < d) (hs : S ^ d = 1) (r : ℤ) (i : Fin d) :
    proj S d r i * proj S d r i = proj S d r i := by
  have h := congrArg (proj S d r i * ·) (sum_proj (S:=S) hd r)
  rwa [Matrix.mul_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)
    (fun _ _ ne => proj_zero hd hs r ne.symm), mul_one] at h

lemma twist_zero (hd : 0 < d) (r : ℤ) : twist S d r 0 = 1 := by
  simp [twist, phase, sum_proj hd r]

lemma twist_one (hd : 0 < d) (hs : S ^ d = 1) (r : ℤ) : twist S d r 1 = S := by
  change ∑ i, root d r i • proj S d r i = S
  simp_rw [←mul_proj hd hs]
  rw [←Matrix.mul_sum, sum_proj hd, mul_one]

lemma twist_proj (hd : 0 < d) (hs : S ^ d = 1) (r : ℤ) (z : ℂ) (i : Fin d) :
    twist S d r z * proj S d r i = phase d r i z • proj S d r i := by
  unfold twist
  simp_rw [Matrix.sum_mul, smul_mul_assoc]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _), proj_idem hd hs]
  intro b _ ne; rw [proj_zero hd hs r ne, smul_zero]

lemma twist_add (hd : 0 < d) (hs : S ^ d = 1) (r : ℤ) (x y : ℂ) :
    twist S d r (x+y) = twist S d r x * twist S d r y := by
  rw [twist, twist.eq_def _ _ _ y, Matrix.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_smul_comm, twist_proj hd hs, phase_add, smul_smul, mul_comm]

lemma commute_twist (r : ℤ) (x : ℂ) {A : Matrix n n ℂ} (h : Commute A S) :
    Commute A (twist S d r x) :=
  Commute.sum_right _ _ _ (fun _ _ => (commute_proj r _ h).smul_right _)

open Groups

lemma stable_twist {P : Submodule ℂ (n → ℂ)} (h : MatStable S P) (r : ℤ) (x : ℂ) :
    MatStable (twist S d r x) P :=
  (matStabilizer P).sum_mem fun _ _ =>
    (matStabilizer P).smul_mem (
      (matStabilizer P).smul_mem ((matStabilizer P).sum_mem fun _ _ =>
        (matStabilizer P).smul_mem ((matStabilizer P).pow_mem h _) _) _) _

lemma closed_stabilizer (P : Submodule ℂ (n → ℂ)) :
    IsClosed (matStabilizer P : Set (Matrix n n ℂ)) :=
  (matStabilizer P).toSubmodule.closed_of_finiteDimensional

lemma stable_exp {P : Submodule ℂ (n → ℂ)} (h : MatStable S P) :
    MatStable (NormedSpace.exp S) P :=
  NormedSpace.exp_mem (R:=ℂ) (closed_stabilizer P) h

/-- Twist is entire and d-periodic. -/
lemma differentiable_twist (r : ℤ) :
    Differentiable ℂ (twist S d r) := by
  unfold twist phase
  fun_prop

lemma twist_degree (hd : 0 < d) (hs : S ^ d = 1) (r : ℤ) :
    twist S d r d = 1 := by
  suffices h : ∀ k : ℕ, twist S d r k = S ^ k by exact (h _).trans hs
  intro k
  induction k with
  | zero => rw [Nat.cast_zero,pow_zero,twist_zero hd]
  | succ k ih => rw [Nat.cast_succ, twist_add hd hs, ih, twist_one hd hs, pow_succ]

lemma twist_neg_mul (hd : 0 < d) (hs : S ^ d = 1) (r : ℤ) (z : ℂ) :
    twist S d r (-z) * twist S d r z = 1 := by
  rw [←twist_add hd hs, neg_add_cancel, twist_zero hd]

lemma twist_mul_neg (hd : 0 < d) (hs : S ^ d = 1) (r : ℤ) (z : ℂ) :
    twist S d r z * twist S d r (-z) = 1 := by
  rw [←twist_add hd hs, add_neg_cancel, twist_zero hd]

def unip (T : Matrix n n ℂ) (z : ℂ) : Matrix n n ℂ :=
  NormedSpace.exp (z • Monodromy.logarithm T)

/-- Finite-order part. -/
def semi (T : Matrix n n ℂ) : Matrix n n ℂ := unip T (-1) * T

/-- Frame in which the downstairs extension is read. In particular,
this is an expression for frame vectors in flat coordinates, not its inverse. -/
def frame (T : Matrix n n ℂ) (d : ℕ) (r : ℤ) (z : ℂ) : Matrix n n ℂ :=
  unip T z * twist (semi T) d r z

variable (T : Matrix n n ℂ)

lemma unip_zero : unip T 0 = 1 := by simp [unip, NormedSpace.exp_zero]

lemma unip_add (x y : ℂ) : unip T (x+y) = unip T x * unip T y := by
  unfold unip
  rw [add_smul, Matrix.exp_add_of_commute]
  exact ((Commute.refl _).smul_left _).smul_right _

lemma commute_log : Commute (Monodromy.logarithm T) T := by
  unfold Monodromy.logarithm
  split
  · unfold unipotentLog
    exact (Commute.sum_left _ _ _ (fun _ _ =>
      ((((Commute.refl T).pow_left _).sub_left (Commute.one_left T)).pow_left _).smul_left _
      )).smul_left _
  · exact Commute.zero_left _

lemma log_unip (x : ℂ) : Commute (Monodromy.logarithm T) (unip T x) :=
  ((Commute.refl _).smul_right _).exp_right

lemma log_semi : Commute (Monodromy.logarithm T) (semi T) :=
  (log_unip T _).mul_right (commute_log T)

lemma unip_twist (r : ℤ) (x y : ℂ) :
    Commute (unip T x) (twist (semi T) d r y) :=
  ((commute_twist _ _ (log_semi T)).smul_left _).exp_left

lemma unip_semi_one : unip T 1 * semi T = T := by
  rw [semi, ←mul_assoc, ←unip_add, add_neg_cancel, unip_zero, one_mul]

lemma semi_pow {W : Fil n} {F : ℂ → Fil n} (h : AdmissibleBoundary T W F)
    (hc : IsUnipotentCover T d) : semi T ^ d = 1 := by
  have hcom : Commute (unip T (-1)) T := ((commute_log T).smul_left _).exp_left
  have hn : (unip T (-1)) ^ d = unip T (-d) := by
    unfold unip
    rw [←Matrix.exp_nsmul, ←Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_neg_one]
  rw [semi, hcom.mul_pow, hn, ←h.exp _ hc]
  change unip T (-d) * unip T d = 1
  rw [←unip_add, neg_add_cancel, unip_zero]

lemma stable_unip {P : Submodule ℂ (n → ℂ)} (h : MatStable (Monodromy.logarithm T) P) (x : ℂ) :
    MatStable (unip T x) P := stable_exp (h.smul _)

lemma frame_add (hd : 0 < d) (hs : semi T ^ d = 1) (r : ℤ) (x y : ℂ) :
    frame T d r (x+y) = frame T d r x * frame T d r y := by
  unfold frame
  rw [twist_add hd hs, unip_add, mul_assoc, ←mul_assoc (unip T y), (unip_twist T _ y x).eq]
  simp only [mul_assoc]

lemma frame_zero (hd : 0 < d) (r : ℤ) : frame T d r 0 = 1 := by
  rw [frame, unip_zero, twist_zero hd, one_mul]

lemma frame_one (hd : 0 < d) (hs : semi T ^ d = 1) (r : ℤ) : frame T d r 1 = T := by
  rw [frame, twist_one hd hs, unip_semi_one]

/-- Residue times 2πi, displayed in terms of the projectors. -/
def slope (T : Matrix n n ℂ) (d : ℕ) (r : ℤ) : Matrix n n ℂ :=
  Monodromy.logarithm T + ∑ i : Fin d,
    (2 * Real.pi * Complex.I * ((r:ℂ) + i.val) / d) • proj (semi T) d r i

open scoped Matrix.Norms.Operator in
lemma frame_deriv_zero (hd : 0 < d) (r : ℤ) :
    HasDerivAt (frame T d r) (slope T d r) 0 := by
  have hu : HasDerivAt (unip T) (Monodromy.logarithm T) 0 := by
    unfold unip
    have h := hasDerivAt_exp_smul_const (Monodromy.logarithm T) (0:ℂ)
    rw [zero_smul, NormedSpace.exp_zero, one_mul] at h
    exact h
  have hp (i : Fin d) : HasDerivAt (phase d r i)
      (2 * Real.pi * Complex.I * ((r:ℂ) + i.val) / d) 0 := by
    unfold phase
    simpa using (((((hasDerivAt_id' (0:ℂ)).const_mul
      (2 * Real.pi * Complex.I)).mul_const ((r:ℂ) + i.val)).div_const d).cexp)
  have ht : HasDerivAt (twist (semi T) d r)
      (∑ i : Fin d, (2 * Real.pi * Complex.I * ((r:ℂ) + i.val) / d) •
        proj (semi T) d r i) 0 :=
    HasDerivAt.fun_sum (fun i _ => (hp i).smul_const _)
  have h := hu.mul ht
  rw [twist_zero hd, unip_zero, mul_one, one_mul] at h
  exact h

open scoped Matrix.Norms.Operator in
lemma frame_deriv (hd : 0 < d) (hs : semi T ^ d = 1) (r : ℤ) (z : ℂ) :
    HasDerivAt (frame T d r) (frame T d r z * slope T d r) z := by
  have h := frame_deriv_zero T hd r
  rw [←sub_self z] at h
  have h' := (h.comp_sub_const z z).const_mul (frame T d r z)
  simp_rw [←frame_add T hd hs, add_sub_cancel] at h'
  exact h'

end Canonical
end OAI.NumberTheory.Transcendence.IteratedPeriods
