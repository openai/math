module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Laurent.MatrixHeight
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Fourier interpolation of Laurent coefficients

For Laurent exponents in the box of radius `d`, sample a torus grid of
roots of unity of order `2 * d + 1` or `2 * d + 2`. At a finite place, at
least one of these orders is a local unit. Fourier inversion bounds each
coefficient matrix by the same operator norm bound as the evaluations.

This file adapts the interpolation in
`OAI.NumberTheory.Transcendence.Schanuel.MatrixHeight.Coefficients`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Laurent
open OAI.NumberTheory.Transcendence.Schanuel
open AddMonoidAlgebra Places
open scoped Matrix Matrix.Norms.L2Operator Kronecker

variable {I : Type} [Fintype I]

variable {d m : ℕ} {ζ : ℂˣ}

/-- Orthogonality in one coordinate. -/
private lemma orth₁ {α : ℤ} (hm : α.natAbs < m) (ha : α ≠ 0)
    (hz : IsPrimitiveRoot (ζ : ℂ) m) :
    ∑ j : Fin m, ((ζ : ℂ) ^ (j : ℕ)) ^ α = 0 := by
  have e (j : ℕ) : ((ζ : ℂ) ^ j) ^ α = ((ζ : ℂ) ^ α) ^ j := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  have he : (ζ : ℂ) ^ α ≠ 1 := by
    intro h
    have : m ∣ α.natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr ((hz.zpow_eq_one_iff_dvd α).mp h)
    exact (Nat.not_lt.mpr (Nat.le_of_dvd (by omega) this)) hm
  simp_rw [e]
  rw [Fin.sum_univ_eq_sum_range, geom_sum_eq he, ← e, hz.pow_eq_one, one_zpow,
    sub_self, zero_div]

private def phase (ζ : ℂˣ) (j : I → Fin m) (i : I) : ℂˣ := ζ ^ (j i : ℕ)

private lemma orth [DecidableEq I] (hm : 2*d < m) (hz : IsPrimitiveRoot (ζ : ℂ) m)
    {a b : I → ℤ} (ha : a ∈ box I d) (hb : b ∈ box I d) (hne : b ≠ a) :
    ∑ j : I → Fin m, (powz (phase ζ j) (-a + b) : ℂ) = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
  simp only [powz, phase, Units.coe_prod, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val]
  rw [← Fintype.prod_sum (fun i (j : Fin m) => ((ζ : ℂ) ^ (j : ℕ)) ^ ((-a+b) i))]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  refine orth₁ (α := (-a+b) i) ?_ ?_ hz
  · have := mem_box.mp ha i
    have := mem_box.mp hb i
    simp only [Pi.add_apply, Pi.neg_apply]
    omega
  · simp only [Pi.add_apply, Pi.neg_apply]
    omega

private lemma inversion [DecidableEq I] (hm : 2*d < m) (hz : IsPrimitiveRoot (ζ : ℂ) m)
    {a : I → ℤ} (ha : a ∈ box I d) (σ : ℂ →+* ℂ) (z : I → ℂˣ)
    {f : Laurent I} (hf : f.coeff.support ⊆ box I d) :
    ∑ j : I → Fin m, (powz (phase ζ j) (-a) : ℂ) * eval σ (z * phase ζ j) f =
      Fintype.card (I → Fin m) * (powz z a * σ (f.coeff a)) := by
  calc
    _ = ∑ j : I → Fin m, ∑ b ∈ box I d,
        (powz (phase ζ j) (-a + b) : ℂ) * (powz z b * σ (f.coeff b)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [eval_eq_sum _ _ _ hf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [powz_mul, powz_add]
      simp only [Units.val_mul]
      ring
    _ = _ := by
      rw [Finset.sum_comm, Finset.sum_eq_single_of_mem a ha]
      · simp [powz_zero]
      · intro b hb hne
        rw [← Finset.sum_mul, orth hm hz ha hb hne, zero_mul]

/-- One of the two successive grid orders has absolute value at least one. -/
private lemma grid (v : Place) (d : ℕ) :
    ∃ m : ℕ, 2*d < m ∧ m ≤ 2*d+2 ∧ 1 ≤ v.abv m := by
  cases v with
  | arch σ =>
    refine ⟨2*d+1, by omega, by omega, ?_⟩
    rw [Place.abv_arch, map_natCast, Complex.norm_natCast]
    exact_mod_cast Nat.succ_pos (2*d)
  | fin w =>
    have h := w.nonarch (((2*d+1+1 : ℕ) : ℂ)) (-((2*d+1 : ℕ) : ℂ))
    rw [AbsoluteValue.map_neg, ← sub_eq_add_neg, Nat.cast_succ,
      add_sub_cancel_left, map_one, ← Nat.cast_succ, le_max_iff] at h
    simp only [Place.abv_fin]
    rcases h with h | h <;> exact ⟨_, by omega, by omega, h⟩

private lemma abv_card (v : Place) (N : ℕ) (hN : 0 < N) (hm : 1 ≤ v.abv N) :
    Real.exp (Real.log N * v.a) ≤ v.abv N := by
  cases v with
  | arch σ =>
    rw [Place.a_arch, mul_one, Real.exp_log (by positivity),
      Place.abv_arch, map_natCast, Complex.norm_natCast]
  | fin w =>
    simpa only [Place.a_fin, mul_zero, Real.exp_zero] using hm

/-- A grid of unit multipliers with bounded interpolation weights.
Sampling at the multiples of `z` recovers each coefficient times the
corresponding Laurent monomial at `z`. -/
structure InterpolationGrid (v : Place) (I : Type) [Fintype I] (d : ℕ) where
  J : Type
  [fin : Fintype J]
  [ne : Nonempty J]
  card : Fintype.card J ≤ (2*d+2) ^ Fintype.card I
  u : J → I → ℂˣ
  unit : ∀ j i, v.abv (u j i) = 1
  w : (I → ℤ) → J → ℂ
  bound : ∀ a j, v.abv (w a j) ≤ Real.exp (-(Real.log (Fintype.card J) * v.a))
  extract {a : I → ℤ} (ha : a ∈ box I d) (σ : ℂ →+* ℂ) (z : I → ℂˣ)
      {f : Laurent I} (hf : f.coeff.support ⊆ box I d) :
    (powz z a : ℂ) * σ (f.coeff a) = ∑ j, w a j * eval σ (z * u j) f

attribute [instance] InterpolationGrid.fin InterpolationGrid.ne

lemma exists_interpolationGrid (v : Place) (I : Type) [Fintype I] (d : ℕ) :
    Nonempty (InterpolationGrid v I d) := by
  classical
  obtain ⟨m, hm, hi, hv⟩ := grid v d
  have : NeZero m := ⟨by omega⟩
  obtain ⟨q,hq⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ m
  let ζ : ℂˣ := (hq.isUnit (NeZero.ne _)).unit
  have hz : IsPrimitiveRoot (ζ : ℂ) m := hq
  have hz1 : v.abv (ζ : ℂ) = 1 := by
    rw [← pow_eq_one_iff_of_nonneg (v.abv.nonneg _) (NeZero.ne m),
      ← map_pow, hz.pow_eq_one, map_one]
  have unit (j : I → Fin m) (i : I) : v.abv (phase ζ j i) = 1 := by
    simp [phase, hz1]
  let N := Fintype.card (I → Fin m)
  have hN : 0 < N := Fintype.card_pos
  refine ⟨{
    J := I → Fin m
    card := by simpa using Nat.pow_le_pow_left hi (Fintype.card I)
    u := phase ζ
    unit := unit
    w := fun a j => (N : ℂ)⁻¹ * powz (phase ζ j) (-a)
    bound := ?_
    extract := ?_
  }⟩
  · intro a j
    rw [map_mul, abv_powz_one v.abv (unit j), mul_one, map_inv₀, Real.exp_neg]
    refine inv_anti₀ (Real.exp_pos _) ?_
    refine abv_card _ _ hN ?_
    simp
    exact one_le_pow₀ hv
  · intro a ha σ z f hf
    simp_rw [mul_assoc ((N : ℂ)⁻¹), ← Finset.mul_sum, inversion hm hz ha _ _ hf]
    exact (inv_mul_cancel_left₀ (show (N : ℂ) ≠ 0 from by exact_mod_cast hN.ne') _).symm

variable {v : Place} {X Y : Type} {A : Matrix X Y (Laurent I)}

lemma InterpolationGrid.w_le_one (n : InterpolationGrid v I d) (a : I → ℤ) (j : n.J) :
    v.abv (n.w a j) ≤ 1 := by
  refine (n.bound a j).trans (Real.exp_le_one_iff.mpr ?_)
  exact neg_nonpos.mpr (mul_nonneg
    (Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := n.J))) v.a_nonneg)

lemma InterpolationGrid.extract_matrix (n : InterpolationGrid v I d) {a : I → ℤ} (ha : a ∈ box I d)
    (σ : ℂ →+* ℂ) (z : I → ℂˣ) (hA : ∀ i j, (A i j).coeff.support ⊆ box I d) :
    (powz z a : ℂ) • (coeffMat A a).map σ =
      ∑ j, n.w a j • run σ (z * n.u j) A := by
  ext i j
  simp only [Matrix.smul_apply, Matrix.sum_apply]
  exact n.extract ha σ z (hA i j)

variable [Fintype X] [Fintype Y] [DecidableEq Y] {b : ℝ}

/-- A unit-torus operator height bound applies to every coefficient matrix. -/
lemma Pays.coeff (h : Pays v b A) (a : I → ℤ) :
    MatrixHeight.LocalBound v b (coeffMat A a) := by
  obtain ⟨d,hd⟩ := exists_box_family (fun e : X × Y => A e.1 e.2)
  by_cases ha : a ∈ box I d
  swap
  · have he : coeffMat A a = 0 := by
      ext i j
      exact Finsupp.notMem_support_iff.mp (fun h => ha (hd (i,j) h))
    rw [he]
    exact .zero
  obtain ⟨n⟩ := exists_interpolationGrid v I d
  have e := n.extract_matrix ha (.id _) 1 (A := A) (fun i j => hd (i,j))
  have e' : coeffMat A a = ∑ j, n.w a j • run (.id _) (n.u j) A := by
    simpa [powz] using e
  rw [e']
  simpa using MatrixHeight.LocalBound.sum (s := Finset.univ) fun j _ =>
    (h (n.u j) (n.unit j)).smul (n.bound a j)

lemma Paid.coeff {μ : Law} (h : Paid μ b A) (a : I → ℤ) :
    MatrixHeight.MeanBound μ b (coeffMat A a) :=
  MatrixHeight.MeanMajorant.imp h fun _ _ p => p.coeff a

lemma exists_paid (μ : Law) (A : Matrix X Y (Laurent I)) : ∃ b, Paid μ b A := by
  classical
  induction A using Matrix.induction_on' with
  | h_zero => exact ⟨_, .zero⟩
  | h_add _ _ h k => exact ⟨_, h.choose_spec.add k.choose_spec⟩
  | h_std_basis i j f =>
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => rw [Matrix.single_zero]; exact ⟨_, .zero⟩
    | add _ _ h k =>
      rw [Matrix.single_add]
      exact ⟨_, h.choose_spec.add k.choose_spec⟩
    | single a c =>
      have t : MatrixHeight.MeanBound μ 0 (Matrix.single i j 1) := by
        refine MatrixHeight.MeanMajorant.zero fun v => ?_
        cases v
        · rw [MatrixHeight.LocalBound, Matrix.map_single, Matrix.l2_opNorm_single]
          simp
        · intro i' j'
          simp only [Matrix.single, Matrix.of_apply]
          split <;> simp
      have h := (Paid.map_C (t.smul c)).shift a
      rw [Matrix.smul_single, smul_eq_mul, mul_one, Matrix.map_single,
        Matrix.smul_single, smul_eq_mul, show C (I := I) c = single 0 c from rfl,
        single_mul_single, add_zero a, one_mul] at h
      exact ⟨_, h⟩

variable {s : Finset (I → ℤ)} {r : ℝ} {z : I → ℂˣ}

/-- An evaluation bound from coefficient height bounds. The support size
contributes at archimedean places. -/
lemma pays_run (hs : ∀ i j, (A i j).coeff.support ⊆ s)
    (σ : ℂ →+* ℂ)
    (h : ∀ a ∈ s, MatrixHeight.LocalBound v b ((coeffMat A a).map σ))
    (hz : ∀ a ∈ s, v.abv (powz z a) ≤ Real.exp r) :
    MatrixHeight.LocalBound v (Real.log s.card * v.a + (r+b)) (run σ z A) := by
  rw [run_eq_sum _ _ _ hs]
  exact MatrixHeight.LocalBound.sum fun a ha => (h a ha).smul (hz a ha)

lemma Pays.of_coeff (hs : ∀ i j, (A i j).coeff.support ⊆ s)
    (h : ∀ a ∈ s, MatrixHeight.LocalBound v b (coeffMat A a)) :
    Pays v (Real.log s.card * v.a + b) A := by
  intro z hz
  have h' : ∀ a ∈ s, v.abv (powz z a) ≤ Real.exp 0 := fun _ _ => by
    rw [abv_powz_one v.abv hz, Real.exp_zero]
  simpa only [zero_add] using pays_run hs (.id _) h h'

lemma Pays.run_arch {σ : Arch}
    (h : Pays (.arch σ) b A) (hs : ∀ i j, (A i j).coeff.support ⊆ s)
    (hz : ∀ a ∈ s, ‖(powz z a : ℂ)‖ ≤ Real.exp r) :
    ‖run σ.toAlgHom.toRingHom z A‖ ≤ Real.exp (Real.log s.card + (r+b)) := by
  have heval := pays_run (v := .arch 1) hs σ.toAlgHom.toRingHom
    (fun a _ => (show MatrixHeight.LocalBound (.arch σ) b (coeffMat A a) from h.coeff a)) hz
  rw [Place.a_arch, mul_one] at heval
  exact heval

lemma Pays.run_fin {v w : FinitePlace}
    (h : Pays (.fin v) b A) (hs : ∀ i j, (A i j).coeff.support ⊆ s)
    (σ : ℂ →+* ℂ) (hσ : ∀ x, w.abv (σ x) = v.abv x)
    (hz : ∀ a ∈ s, w.abv (powz z a) ≤ Real.exp r) :
    ∀ i j, w.abv (run σ z A i j) ≤ Real.exp (r+b) := by
  have hp (a : I → ℤ) (_ : a ∈ s) :
      MatrixHeight.LocalBound (.fin w) b ((coeffMat A a).map σ) := by
    intro i j
    rw [Matrix.map_apply, hσ]
    exact h.coeff a i j
  have heval := pays_run hs σ hp hz
  rw [Place.a_fin, mul_zero, zero_add] at heval
  exact heval

end OAI.NumberTheory.Transcendence.PadicSchanuel.Laurent
