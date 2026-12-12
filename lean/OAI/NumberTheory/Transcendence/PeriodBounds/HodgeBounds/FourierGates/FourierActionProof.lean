module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.FourierAction

/-!
# Fourier amplification: proof

Take Puiseux matrix coefficients through a group representation in two factors.
This immediately gives multiplicativity. The factors are norm-preserving
in all embeddings, so the pole, coefficient and bulk bounds persist with
no loss. The evaluation identity is first checked on each summand, then we
sum through the Fourier transformation.

Uses the very apt primitives from our prior PeriodRelations (`Window.DFT`, including its
modulation formula; `CrossBlock`; matrix norm API in `Hilbert`), recent Puiseux,
Mathlib. See also our prior `OAI.NumberTheory.Transcendence.PadicSchanuel` re phases and sampling in coefficient
bounds in other settings.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
namespace Pump

open Arith OAI.NumberTheory.Transcendence.Schanuel Window VolumeComparison Puiseux Matrix Filter
open scoped Kronecker Fin.CommRing Matrix.Norms.L2Operator

variable {K X Y : Type} [Field K] (ζ : K) (n d : ℕ) [NeZero n]

lemma coeffM_pump (M : Matrix X Y (Puiseux Bool K)) (i) :
    coeffM (pump ζ n d M) i =
      kick K n (i true) ⊗ₖ (flag ζ d (i false) ⊗ₖ coeffM M i) := rfl

@[simp] lemma kick_zero : kick K n 0 = 1 := by
  ext
  simp [kick, one_apply]

lemma kick_add (i j : ℤ) : kick K n (i + j) = kick K n i * kick K n j := by
  ext
  simp only [mul_apply, kick, of_apply, ite_mul, one_mul, zero_mul,
    Int.cast_add, ← sub_sub, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

@[simp] lemma flag_zero : flag ζ d 0 = 1 := by
  simp [flag]

lemma flag_add (hz : ζ ≠ 0) (i j : ℤ) :
    flag ζ d (i + j) = flag ζ d i * flag ζ d j := by
  simp [flag, zpow_add₀ (pow_ne_zero _ hz)]

private lemma viaCoeff {M N : Matrix X Y (Puiseux Bool K)}
    (h : ∀ i, coeffM M i = coeffM N i) : M = N := by
  ext x y i
  exact congrArg (fun A => A x y) (h i)

lemma pump_C (M : Matrix X Y K) :
    pump ζ n d (M.map HahnSeries.C) =
      (1 ⊗ₖ (1 ⊗ₖ M)).map HahnSeries.C := by
  classical
  refine viaCoeff fun i => ?_
  rw [coeffM_pump, coeffM_C, coeffM_C]
  split
  · subst i; simp
  · simp

lemma pump_one [DecidableEq X] :
    pump ζ n d (1 : Matrix X X (Puiseux Bool K)) = 1 := by
  simpa using pump_C ζ n d (1 : Matrix X X K)

lemma pump_mul [Fintype X] (hz : ζ ≠ 0) (M N : Matrix X X (Puiseux Bool K)) :
    pump ζ n d (M * N) = pump ζ n d M * pump ζ n d N := by
  classical
  apply viaCoeff
  intro i
  obtain ⟨s, h, h'⟩ := ((eventually_coeffM_mul M N i).and
    (eventually_coeffM_mul (pump ζ n d M) (pump ζ n d N) i)).exists
  rw [coeffM_pump, h, h']
  simp_rw [coeffM_pump, ← mul_kronecker_mul, ← kick_add,
    ← flag_add _ _ hz, Pi.sub_apply, add_sub_cancel]
  ext
  simp [Matrix.sum_apply, Finset.mul_sum]

variable (v : Option Nat.Primes) (σ : K →+* completedAt v)

lemma kick_map (j) : (kick K n j).map σ = kick (completedAt v) n j := by
  ext
  simp [kick, apply_ite σ]

lemma kick_op (j) : opNorm v ((kick K n j).map σ) = 1 := by
  rw [kick_map]
  apply le_antisymm
  · have h : kick (completedAt v) n j = (1 : Matrix (Fin n) (Fin n) _).submatrix
        (· - (j : Fin n)) id := by ext; rfl
    rw [h]
    exact (opNorm_submatrix _ _ sub_left_injective Function.injective_id).trans
      (opNorm_one_le ..)
  · simpa [kick] using entry_le_opNorm v (kick (completedAt v) n j) (j : Fin n) 0

lemma flag_map (j) : (flag ζ d j).map σ = flag (σ ζ) d j := by
  ext
  simp [flag, diagonal_apply, apply_ite σ]

variable [NeZero d] (h : IsPrimitiveRoot ζ d)
include h

lemma norm_σ : ‖σ ζ‖ = 1 := by
  apply (pow_left_strictMonoOn₀ (NeZero.ne d)).injOn (norm_nonneg _) zero_le_one
  dsimp
  rw [one_pow, ← norm_pow, ← map_pow, h.pow_eq_one, map_one, norm_one]

lemma flag_op (j) : opNorm v ((flag ζ d j).map σ) = 1 := by
  rw [flag_map]
  have h' := norm_σ ζ d v σ h
  apply le_antisymm
  · unfold flag
    cases v with
    | none =>
      rw [opNorm_none, l2_opNorm_diagonal]
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro b
      rw [norm_zpow, norm_pow]
      simp [h']
    | some p =>
      refine opNorm_some_le _ _ (by simp) zero_le_one fun x y => ?_
      simp [diagonal_apply]
      split <;> simp [h']
  · simpa [flag] using entry_le_opNorm v (flag (σ ζ) d j) 0 0

omit h [NeZero d] in
lemma coeff_map (M : Matrix X Y (Puiseux Bool K)) (i) :
    (coeffM (pump ζ n d M) i).map σ =
      ((kick K n (i true)).map σ) ⊗ₖ
        (((flag ζ d (i false)).map σ) ⊗ₖ ((coeffM M i).map σ)) := by
  rw [coeffM_pump]
  ext
  simp

lemma coeff_op [Fintype X] [Fintype Y] (M : Matrix X Y (Puiseux Bool K)) (i) :
    opNorm v ((coeffM (pump ζ n d M) i).map σ) =
      opNorm v ((coeffM M i).map σ) := by
  rw [coeff_map, opNorm_kron, opNorm_kron, kick_op, flag_op _ _ _ _ h, one_mul, one_mul]

variable (σc : K →+* ℂ) (z : Bool → ℂ) (M : Matrix X X (Puiseux Bool K))
private def line (σ : K →+* ℂ) (z : Bool → ℂ) (M : Matrix X X (Puiseux Bool K))
    (i : Bool → ℤ) : Matrix X X ℂ :=
  of fun x y => term σ z (M x y) i

omit h [NeZero d] in
private lemma term_pump (i) :
    line σc z (pump ζ n d M) i =
    kick ℂ n (i true) ⊗ₖ (flag (σc ζ) d (i false) ⊗ₖ line σc z M i) := by
  ext
  simp [line, term, pump, kick, flag, diagonal_apply, apply_ite σc, mul_assoc]

omit h [NeZero n] [NeZero d] in
lemma mon_read (ω : ℂ) (l : Fin n) (b : Fin d) (i) :
    mon (read ω z l b) i =
    ((sample l : ℂ) ^ i true) * (((ω ^ b.val) ^ i false) * mon z i) := by
  simp [mon, read, mul_zpow]
  ring

lemma absolute_pump (ha : AbsoluteM σc z M) :
    AbsoluteM σc z (pump ζ n d M) := by
  intro x y
  constructor
  · intro i hi
    apply (ha x.2.2 y.2.2).regular
    intro h0
    exact hi (by simp [pump, h0])
  · refine (ha x.2.2 y.2.2).summable.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => ?_
    change ‖line σc z _ i x y‖ ≤ ‖line σc z _ i _ _‖
    rw [term_pump]
    have hz : ‖σc ζ‖ = 1 := norm_σ ζ d none σc h
    simp only [kroneckerMap_apply, kick, flag, diagonal_apply, of_apply]
    split_ifs <;> simp [hz]

omit [NeZero n] in
lemma absolute_read (l : Fin n) (b : Fin d) (ha : AbsoluteM σc z M) :
    AbsoluteM σc (read (σc ζ) z l b) M := by
  have hz : ‖σc ζ‖ = 1 := norm_σ ζ d none σc h
  intro x y
  constructor
  · intro i hi j hj
    have hz' : σc ζ ≠ 0 := norm_ne_zero_iff.mp (hz.symm ▸ one_ne_zero)
    exact (ha x y).regular i hi j (by cases j <;> simpa [read, hz'] using hj)
  · refine (ha x y).summable.congr fun i => ?_
    simp [term, mon_read, hz]

omit h

omit [NeZero d] [NeZero n] in
private lemma cross_line (i) :
    OAI.Analysis.MatrixNorm.rowBlockDiagonal (fun l => OAI.Analysis.MatrixNorm.rowBlockDiagonal (fun b => line σc (read (σc ζ) z l b) M i)) =
      diagonal (fun l : Fin n => (sample l : ℂ) ^ i true) ⊗ₖ
        (flag (σc ζ) d (i false) ⊗ₖ line σc z M i) := by
  ext ⟨l,b,x⟩ ⟨l',b',y⟩
  simp [OAI.Analysis.MatrixNorm.rowBlockDiagonal_apply, flag, diagonal_apply, line, term, mon_read]
  split_ifs <;> ring

lemma dft_kick (j : ℤ) :
    dft n * diagonal (fun l => (sample l : ℂ) ^ j) * (dft n)ᴴ =
      kick ℂ n j := by
  have e (l : Fin n) : sample l ^ j = sample l ^ (j : Fin n).val := by
    have de := Int.emod_nonneg j (show (n : ℤ) ≠ 0 by exact_mod_cast NeZero.ne n)
    rw [Fin.val_intCast, ← zpow_natCast, Int.toNat_of_nonneg de]
    exact zpow_eq_zpow_emod j (by rw [zpow_natCast, sample_pow])
  simp_rw [← Circle.coe_zpow, e, Circle.coe_pow,
    dft_mul_diag_pow_mul_conjTranspose, Fin.ofNat_val_eq_self]
  rfl

-- Summation through the Fourier change.
variable {n d} [Fintype X] [DecidableEq X]

include h in
lemma pump_eval (ha : AbsoluteM σc z M) :
    evalM σc z (pump ζ n d M) =
      prism (fun l b => evalM σc (read (σc ζ) z l b) M) := by
  have hs : HasSum
      (fun i => OAI.Analysis.MatrixNorm.rowBlockDiagonal (fun l : Fin n => OAI.Analysis.MatrixNorm.rowBlockDiagonal (fun b : Fin d =>
        line σc (read (σc ζ) z l b) M i)))
      (OAI.Analysis.MatrixNorm.rowBlockDiagonal (fun l => OAI.Analysis.MatrixNorm.rowBlockDiagonal (fun b =>
        evalM σc (read (σc ζ) z l b) M))) := by
    apply tendsto_pi_nhds.mpr
    rintro ⟨l,b,x⟩
    apply tendsto_pi_nhds.mpr
    rintro ⟨l',b',y⟩
    simp only [Matrix.sum_apply, OAI.Analysis.MatrixNorm.rowBlockDiagonal_apply]
    split_ifs
    · exact (absolute_read ζ n d h σc z M l b ha x y).hasSum
    all_goals exact hasSum_zero
  have hp : HasSum (line σc z (pump ζ n d M)) (evalM σc z (pump ζ n d M)) := by
    apply tendsto_pi_nhds.mpr
    intro x
    apply tendsto_pi_nhds.mpr
    intro y
    simp only [Matrix.sum_apply]
    exact (absolute_pump ζ n d h σc z M ha x y).hasSum
  refine hp.unique (((hs.mul_left (dft n ⊗ₖ 1)).mul_right ((dft n)ᴴ ⊗ₖ 1)).congr_fun ?_)
  intro i
  rw [term_pump, cross_line, ← mul_kronecker_mul, ← mul_kronecker_mul, dft_kick,
    Matrix.one_mul, Matrix.mul_one]

omit [NeZero n] [NeZero d] in
lemma det_prism (A : Fin n → Fin d → Matrix X X ℂ) :
    (prism A).det = ∏ l, ∏ b, (A l b).det := by
  rw [prism, det_mul, det_mul, mul_comm _ (det (OAI.Analysis.MatrixNorm.rowBlockDiagonal _)), mul_assoc, ← det_mul,
    ← mul_kronecker_mul, dft_mul_conjTranspose, Matrix.one_mul,
    one_kronecker_one, det_one, mul_one]
  simp only [OAI.Analysis.MatrixNorm.rowBlockDiagonal, det_reindex_self, det_blockDiagonal]

omit [NeZero n] [NeZero d] in
lemma prism_sub (A : Fin n → Fin d → Matrix X X ℂ) (p : Equiv.Perm (Fin d)) :
    (prism A).submatrix (branch p) (branch p) = prism (fun l b => A l (p b)) := by
  have aux (D : Matrix (Fin n) (Fin n) ℂ) :
      (D ⊗ₖ 1).submatrix (branch (X := X) p) (branch (X := X) p) = D ⊗ₖ 1 := by
    ext ⟨l,b,x⟩ ⟨l',b',y⟩
    simp [branch, one_apply]
  rw [prism, prism, ← submatrix_mul_equiv _ _ (branch p) (branch p),
    ← submatrix_mul_equiv _ _ (branch p) (branch p), aux, aux]
  congr 2
  ext ⟨l,b,x⟩ ⟨l',b',y⟩
  simp [OAI.Analysis.MatrixNorm.rowBlockDiagonal_apply, branch]

lemma all_branches {ω : ℂ} (hω : IsPrimitiveRoot ω d) (x : ℂ) :
    x ^ d = 1 ↔ ∃ b : Fin d, ω ^ b.val = x := by
  constructor
  · intro e
    obtain ⟨b, hb, hb'⟩ := hω.eq_pow_of_pow_eq_one e
    exact ⟨⟨b, hb⟩, hb'⟩
  · rintro ⟨b, rfl⟩
    rw [pow_right_comm, hω.pow_eq_one, one_pow]

lemma reorder_branch {ω ω' x y : ℂ} (hω : IsPrimitiveRoot ω d) (hω' : IsPrimitiveRoot ω' d)
    (he : x ^ d = y ^ d) :
    ∃ p : Equiv.Perm (Fin d), ∀ b : Fin d, x * ω ^ (p b).val = y * ω' ^ b.val := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [zero_pow (NeZero.ne d)] at he
    obtain rfl := show y = 0 from by_contra fun hy => pow_ne_zero d hy he.symm
    exact ⟨1, by simp⟩
  have hy : y ≠ 0 := fun h => pow_ne_zero d hx (he.trans (by rw [h, zero_pow (NeZero.ne d)]))
  have ex (b : Fin d) : ∃ c : Fin d, x * ω ^ c.val = y * ω' ^ b.val := by
    obtain ⟨c, hc⟩ := (all_branches hω ((y * ω' ^ b.val) / x)).mp (by
      rw [div_pow, mul_pow, pow_right_comm ω', hω'.pow_eq_one, one_pow, mul_one,
        ← he, div_self (pow_ne_zero d hx)])
    exact ⟨c, by rw [hc, mul_div_cancel₀ _ hx]⟩
  choose p hp using ex
  have hinj : Function.Injective p := fun b b' heq =>
    Fin.ext (hω'.pow_inj b.isLt b'.isLt (mul_left_cancel₀ hy (by rw [← hp, ← hp, heq])))
  exact ⟨Equiv.ofBijective p (Finite.injective_iff_bijective.mp hinj), hp⟩

include h

theorem cert : Cert K X ζ n d where
  coeff := coeffM_pump _ _ _
  kick_op := kick_op _
  flag_op _ _ := flag_op _ _ _ _ h
  pole hm i hi := hm i fun h0 => hi (by rw [coeffM_pump, h0]; simp)
  guard hm i := by rw [coeff_op _ _ _ _ _ h]; exact hm i
  bulk hm := hm.mono_cost le_rfl fun _ => by unfold fiberCost; rw [coeff_op _ _ _ _ _ h]
  one := pump_one ..
  mul := pump_mul _ _ _ (h.ne_zero (NeZero.ne d))
  abs ha := ⟨absolute_pump _ _ _ h _ _ _ ha,
    fun _ _ => absolute_read _ _ _ h _ _ _ _ _ ha⟩
  eval := pump_eval _ h _ _ _
  det := det_prism
  norm_det A hA := by simp [det_prism, norm_prod, hA]
  modulation := dft_kick _
  allBranches σ :=
    let h' := h.map_of_injective σ.injective
    ⟨h', fun a b e => Fin.ext (h'.pow_inj a.isLt b.isLt e), all_branches h'⟩
  reorder σ ω hw z z' hs he := by
    obtain ⟨p, hp⟩ := reorder_branch (h.map_of_injective σ.injective) hw he
    have hr (l : Fin n) (b : Fin d) : read (σ ζ) z l (p b) = read ω z' l b := by
      funext t; cases t
      · exact hp _
      · simp [read, hs]
    exact ⟨p, hr, fun A => by rw [prism_sub]; simp_rw [hr]⟩

end Pump

theorem fourierAmplification : FourierAmplification :=
  fun _ _ _ _ _ _ _ _ _ _ h => Pump.cert _ h

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
