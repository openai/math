module

import OAI.NumberTheory.Padics.FieldPresentation
public import OAI.NumberTheory.Transcendence.Deep.Gauss.Core
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.NumberTheory.Padics.Complex
import Mathlib.RingTheory.Etale.Field
import Mathlib.Analysis.Polynomial.Norm
import Mathlib.NumberTheory.Padics.RingHoms

/-!
# Integral interpolation

Bounded representatives in the local thickening give integral digit expansions
of the interpolation coordinates. The splitting uses formal smoothness and
the bounds use the Gauss norm.

The single-digit estimate adapts a local norm calculation similar to
Mathlib.NumberTheory.Padics.ProperSpace. This file was modified.
Copyright (c) 2024 Jou Glasheen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jou Glasheen, Kevin Buzzard
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ArithmeticArcs

open Polynomial Filter IsUltrametricDist
open scoped IntermediateField

variable {p R : ℕ} [Fact p.Prime]

/-- The interpolation model: an integer polynomial presenting
a finite local extension (to be cut out to multiplicity `R`). -/
structure InterpolationContext (p R : ℕ) [Fact p.Prime] where
  pos : 0 < R
  t : ℂ_[p]
  t_ne : t ≠ 0
  t_lt : ‖t‖ < 1
  g : ℤ[X]
  monic : g.Monic
  spec : g.map (algebraMap ℤ ℚ_[p]) = minpoly ℚ_[p] t

/-! ### Gauss norm -/

namespace PadGauss

def gauss (p : ℕ) [Fact p.Prime] : AbsoluteValue ℚ_[p][X] ℝ :=
  Gauss.polyAbs (NormedField.toAbsoluteValue ℚ_[p]) norm_add_le_max

scoped instance : NormedCommRing ℚ_[p][X] :=
  { (gauss p).toNormedRing with mul_comm := mul_comm }

scoped instance : IsUltrametricDist ℚ_[p][X] :=
  isUltrametricDist_of_forall_norm_add_le_max_norm
    (Gauss.nonarch_polyAbs (NormedField.toAbsoluteValue ℚ_[p]) norm_add_le_max)

scoped instance : NormOneClass ℚ_[p][X] := ⟨map_one (gauss p)⟩
scoped instance : NormMulClass ℚ_[p][X] := ⟨_root_.map_mul (gauss p)⟩

lemma norm_X : ‖(X : ℚ_[p][X])‖ = 1 := supNorm_X (A := ℚ_[p])
lemma norm_C (x : ℚ_[p]) : ‖C x‖ = ‖x‖ := supNorm_C (a := x)

scoped instance : NormedAlgebra ℚ_[p] ℚ_[p][X] where
  norm_smul_le x f := by rw [← C_mul', norm_mul, norm_C]

lemma norm_coeff (f : ℚ_[p][X]) (i : ℕ) : ‖f.coeff i‖ ≤ ‖f‖ :=
  f.le_supNorm i

lemma norm_le {f : ℚ_[p][X]} {r : ℝ} : ‖f‖ ≤ r ↔ ∀ i, ‖f.coeff i‖ ≤ r :=
  Gauss.gaussNorm_le_iff (NormedField.toAbsoluteValue ℚ_[p])

lemma norm_map_int (f : ℤ[X]) : ‖f.map (algebraMap ℤ ℚ_[p])‖ ≤ 1 :=
  norm_le.mpr fun i => by rw [coeff_map]; exact norm_intCast_le_one ..

lemma norm_aeval {x : ℂ_[p]} (hx : ‖x‖ ≤ 1) (f : ℚ_[p][X]) : ‖aeval x f‖ ≤ ‖f‖ :=
  Gauss.norm_eval_le hx _ fun i =>
    (norm_algebraMap' ℂ_[p] (f.coeff i)).le.trans (norm_coeff f i)

end PadGauss
open PadGauss

namespace InterpolationContext

variable (d : InterpolationContext p R)
local notation "K" => ℚ_[p]

lemma root : aeval d.t d.g = 0 := by
  rw [← aeval_map_algebraMap K, d.spec, minpoly.aeval]

lemma int : IsIntegral K d.t :=
  (show IsIntegral ℤ d.t from ⟨d.g, d.monic, d.root⟩).tower_top

lemma g0 : d.g.coeff 0 ≠ 0 := by
  have h := minpoly.coeff_zero_ne_zero d.int d.t_ne
  rw [← d.spec, coeff_map] at h
  exact fun e => h (by rw [e, _root_.map_zero])

def P : ℤ[X] := d.g ^ R

lemma P0 : d.P.coeff 0 ≠ 0 := by
  rw [P, coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero]
  exact pow_ne_zero _ d.g0

def Pk : K[X] := d.P.map (algebraMap ℤ K)

lemma Pk_eq : d.Pk = minpoly K d.t ^ R := by rw [Pk, P, Polynomial.map_pow, d.spec]

lemma Pk0 : d.Pk.coeff 0 ≠ 0 := by
  rw [Pk, coeff_map]
  exact Int.cast_ne_zero.mpr d.P0

lemma Pk_norm : ‖d.Pk‖ = 1 := by
  have h : d.Pk.Monic := (d.monic.pow R).map _
  refine le_antisymm (norm_map_int _) ?_
  simpa only [h.coeff_natDegree, norm_one] using norm_coeff d.Pk d.Pk.natDegree

/-! ### The section -/

abbrev F := K⟮d.t⟯
def gen : d.F := IntermediateField.AdjoinSimple.gen _ _

lemma val_aeval (f : K[X]) : d.F.val (aeval d.gen f) = aeval d.t f :=
  (aeval_algHom_apply _ _ _).symm

abbrev thick := AdjoinRoot d.Pk

def q : K[X] →ₐ[K] d.thick := AdjoinRoot.mkₐ _

lemma q_zero {f} : d.q f = 0 ↔ d.Pk ∣ f := AdjoinRoot.mk_eq_zero
lemma q_surj : Function.Surjective d.q := AdjoinRoot.mk_surjective

lemma aeval_Pk : aeval d.gen d.Pk = 0 := by
  apply (show Function.Injective d.F.val from Subtype.val_injective)
  rw [d.val_aeval, _root_.map_zero, d.Pk_eq, _root_.map_pow,
    minpoly.aeval, zero_pow d.pos.ne']

def specMap : d.thick →ₐ[K] d.F :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) d.gen d.aeval_Pk

lemma specMap_q (f) : d.specMap (d.q f) = aeval d.gen f :=
  AdjoinRoot.liftAlgHom_mk ..

lemma surj : Function.Surjective d.specMap := by
  intro y
  obtain ⟨f, -, rfl⟩ := (IntermediateField.adjoin.powerBasis d.int).exists_eq_aeval y
  exact ⟨_, d.specMap_q f⟩

lemma nil : IsNilpotent (RingHom.ker d.specMap) := by
  have h : RingHom.ker d.specMap ≤ Ideal.span {d.q (minpoly K d.t)} := by
    intro x hx
    obtain ⟨f, rfl⟩ := d.q_surj x
    rw [RingHom.mem_ker, d.specMap_q] at hx
    exact Ideal.mem_span_singleton.mpr (map_dvd _ (minpoly.dvd _ _ (by
      rw [← d.val_aeval, hx, _root_.map_zero])))
  refine ⟨R, bot_unique ((Ideal.pow_right_mono h R).trans ?_)⟩
  rw [Ideal.span_singleton_pow, ← _root_.map_pow, ← d.Pk_eq, d.q_zero.mpr dvd_rfl,
    Ideal.span_singleton_eq_bot.mpr rfl]

lemma split_exists : ∃ s : d.F →ₐ[K] d.thick, ∀ x, d.specMap (s x) = x := by
  have := IntermediateField.adjoin.finiteDimensional d.int
  have := Algebra.FormallyEtale.of_isSeparable K d.F
  exact ⟨_, Algebra.FormallySmooth.liftOfSurjective_apply (AlgHom.id ..) _ d.surj d.nil⟩

/-- A section of specialization. -/
def σ : d.F →ₐ[K] d.thick := d.split_exists.choose

lemma recover (x) : d.specMap (d.σ x) = x := d.split_exists.choose_spec x

lemma small_exists :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : d.F, ‖x‖ ≤ δ → ∃ H : K[X], ‖H‖ ≤ 1 ∧ d.q H = d.σ x := by
  have := IntermediateField.adjoin.finiteDimensional d.int
  obtain ⟨L, hL⟩ := Module.projective_lifting_property d.q.toLinearMap d.σ.toLinearMap d.q_surj
  obtain ⟨δ, hd, h⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    ((L.continuous_of_finiteDimensional.norm.tendsto 0)
      (ge_mem_nhds (a := 1) (by simp)))
  exact ⟨δ, hd, fun x hx =>
    ⟨L x, h (mem_closedBall_zero_iff.mpr hx), LinearMap.congr_fun hL x⟩⟩

def δ : ℝ := d.small_exists.choose

lemma δ_pos : 0 < d.δ := d.small_exists.choose_spec.1

-- Handy short form of the ultrametric inequality.
lemma usub {A : Type*} [NormedAddCommGroup A] [IsUltrametricDist A]
    {a b : A} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) : ‖a - b‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact (norm_add_le_max a (-b)).trans (max_le ha (by rwa [norm_neg]))

lemma small {x : d.F} {J : ℕ} (hx : ‖x‖ ≤ ‖d.Pk.coeff 0‖ ^ J * d.δ) :
    ∃ H : K[X], ‖H‖ ≤ 1 ∧ d.q H = d.σ x ∧ X ^ J ∣ H := by
  let c := d.Pk.coeff 0
  have hc : c ^ J ≠ 0 := pow_ne_zero _ d.Pk0
  have hx' : ‖(c ^ J)⁻¹ • x‖ ≤ d.δ := by
    rwa [norm_smul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hc), norm_pow]
  obtain ⟨H, hH, hq⟩ := d.small_exists.choose_spec.2 _ hx'
  refine ⟨(C c - d.Pk) ^ J * H, ?_, ?_, ?_⟩
  · rw [norm_mul, norm_pow]
    have hc' := usub ((norm_C c).le.trans ((norm_coeff _ _).trans d.Pk_norm.le)) d.Pk_norm.le
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hc')).trans hH
  · rw [_root_.map_mul, _root_.map_pow, map_sub, d.q_zero.mpr dvd_rfl, sub_zero,
      ← _root_.map_pow, ← _root_.map_mul, ← C_pow, C_mul', map_smul, hq,
      ← map_smul, smul_inv_smul₀ hc]
  · exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (by simp [X_dvd_iff, c]) _) _

/-- An integral polynomial with sufficiently small constant image along the thickening
admits division with integral quotient through the jet. -/
lemma divide {J : ℕ} {W : K[X]} {x : d.F}
    (hw : ‖W‖ ≤ 1) (hq : d.q W = d.σ x)
    (hx : ‖x‖ ≤ ‖d.Pk.coeff 0‖ ^ J * d.δ) :
    ∃ V : K[X], ‖V‖ ≤ 1 ∧ X ^ J ∣ W - d.Pk * V := by
  obtain ⟨H, hH, h, hX⟩ := d.small hx
  obtain ⟨V, e⟩ : d.Pk ∣ W - H := d.q_zero.mp (by rw [map_sub, hq, h, sub_self])
  exact ⟨V, by simpa only [e, norm_mul, d.Pk_norm, one_mul] using usub hw hH,
    by rwa [← e, sub_sub_cancel]⟩

/-! ### Digits -/

lemma digit_exists :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ x : K, ‖x‖ ≤ 1 →
      ∃ a : ℤ, ‖a‖ ≤ B ∧ ‖x - a‖ ≤ ‖d.Pk.coeff 0‖ := by
  have hp : 1 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr d.Pk0) (inv_lt_one_of_one_lt₀ hp)
  refine ⟨(p : ℝ) ^ k, one_le_pow₀ hp.le, fun x hx => ?_⟩
  let z : ℤ_[p] := ⟨x, hx⟩
  refine ⟨z.appr k, by rw [Int.norm_natCast]; exact_mod_cast (z.appr_lt k).le, le_trans ?_ hk.le⟩
  have h := (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mpr (z.appr_spec k)
  change ‖((z - (z.appr k : ℤ_[p])) : K)‖ ≤ _ at h
  simpa [z] using h

def B : ℝ := d.digit_exists.choose

lemma B_ge : 1 ≤ d.B := d.digit_exists.choose_spec.1

lemma digit_aux (H : K[X]) (h : ‖H‖ ≤ 1) :
    ∃ (a : ℤ) (L : K[X]), ‖a‖ ≤ d.B ∧ ‖L‖ ≤ 1 ∧
      d.q H = d.q (C (a : K) + X * L) := by
  obtain ⟨a, ha, ha'⟩ := d.digit_exists.choose_spec.2 (H.coeff 0) ((norm_coeff _ _).trans h)
  let z := (H.coeff 0 - (a : K)) / d.Pk.coeff 0
  have hz : ‖z‖ ≤ 1 := by
    rwa [show ‖z‖ = _ from norm_div _ _, div_le_one (norm_pos_iff.mpr d.Pk0)]
  obtain ⟨L, hL⟩ : X ∣ H - C (a : K) - C z * d.Pk := by
    rw [X_dvd_iff, coeff_sub, coeff_C_mul, coeff_sub, coeff_C_zero]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ d.Pk0).symm
  refine ⟨a, L, ha, ?_, ?_⟩
  · rw [← one_mul ‖L‖, ← norm_X (p := p), ← norm_mul, ← hL, norm_X]
    exact usub (usub h (by rw [norm_C]; exact norm_intCast_le_one ..))
      (by rwa [norm_mul, d.Pk_norm, mul_one, norm_C])
  · rw [← hL, ← add_sub_assoc, add_sub_cancel, map_sub, _root_.map_mul,
      d.q_zero.mpr dvd_rfl, mul_zero, sub_zero]

lemma digits (J : ℕ) (H : K[X]) (h : ‖H‖ ≤ 1) :
    ∃ (D : ℤ[X]) (L : K[X]), D.natDegree ≤ J ∧ (∀ i, ‖D.coeff i‖ ≤ d.B) ∧
      ‖L‖ ≤ 1 ∧ d.q L = d.q H ∧ X ^ J ∣ L - D.map (algebraMap ℤ K) := by
  induction J generalizing H with
  | zero =>
    exact ⟨0, H, by simp, by simpa using zero_le_one.trans d.B_ge, h, rfl, by simp⟩
  | succ J ih =>
    obtain ⟨a, M, ha, hm, he⟩ := d.digit_aux H h
    obtain ⟨D, L, hd, hc, hl, hq, hx⟩ := ih M hm
    refine ⟨C a + X * D, C (a : K) + X * L, ?_, ?_, ?_, ?_, ?_⟩
    · exact natDegree_add_le_of_degree_le (by simp) (natDegree_mul_le.trans (by
        rw [natDegree_X, add_comm]; exact Nat.succ_le_succ hd))
    · rintro (_|i)
      · simpa using ha
      · rw [coeff_add, coeff_X_mul, coeff_C, ite_eq_right i.succ_ne_zero, zero_add]
        exact hc i
    · exact (norm_add_le_max ..).trans (max_le
        (by rw [norm_C]; exact norm_intCast_le_one ..)
        (by rwa [norm_mul, norm_X, one_mul]))
    · rw [he, _root_.map_add, _root_.map_add, _root_.map_mul, _root_.map_mul, hq]
    · rw [pow_succ', Polynomial.map_add, map_C, Polynomial.map_mul, map_X]
      rw [show algebraMap ℤ K a = (a : K) from rfl, add_sub_add_left_eq_sub, ← mul_sub]
      exact mul_dvd_mul_left _ hx

/-- Alternative specialization: evaluate, then take the section. -/
def q' : K[X] →ₐ[K] d.thick :=
  d.σ.comp (aeval d.gen)

def cap : ℝ := (p : ℝ) ^ 2 * d.B

lemma cap_pos : 0 < d.cap :=
  mul_pos (pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) _) (zero_lt_one.trans_le d.B_ge)

/-- Arithmetic interpolation data at a chosen length.
The bounded-coefficient integer polynomial `Z` is visible at zero;
`L` extrapolates the jet to give an exact signal locally, with constant
image along the thickening. -/
structure OffDiagonal (J : ℕ) (z : ℂ_[p]) where
  Z : ℤ[X]
  L : K[X]
  deg : Z.natDegree ≤ J + 1
  coeff (j) : ‖Z.coeff j‖ ≤ d.cap
  zero : X ∣ Z
  zero_L : X ∣ L
  agree : X ^ J ∣ L - Z.map (algebraMap ℤ K)
  norm : ‖L‖ ≤ ‖(p : K)‖ ^ 2
  straight : d.q L = d.q' L
  signal : aeval d.t L = z

lemma OffDiagonal.small {d : InterpolationContext p R} {J z} (s : d.OffDiagonal J z) :
    ‖z‖ ≤ ‖(p : K)‖ ^ 2 := by
  rw [← s.signal]
  exact (norm_aeval d.t_lt.le _).trans s.norm

lemma stroke (x : d.F) (hx : ‖x‖ ≤ ‖d.Pk.coeff 0‖ ^ 1 * d.δ) (J : ℕ) :
    Nonempty (d.OffDiagonal J ((p : ℂ_[p]) ^ 2 * x)) := by
  obtain ⟨A, hA, hq, hX⟩ := d.small hx
  rw [pow_one] at hX
  obtain ⟨H, rfl⟩ := hX
  rw [norm_mul, norm_X, one_mul] at hA
  obtain ⟨D, M, hD, hc, hn, hm, hx⟩ := d.digits J H hA
  let L := C ((p : K) ^ 2) * (X * M)
  let y := (p : K) ^ 2 • x
  have hL : d.q L = d.σ y := by
    unfold L y
    rw [C_mul', map_smul, _root_.map_mul, hm, ← _root_.map_mul, hq, map_smul]
  have hval : aeval d.gen L = y := by rw [← d.specMap_q, hL, d.recover]
  refine ⟨⟨C ((p : ℤ) ^ 2) * (X * D), L, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (natDegree_C_mul_le ..).trans (natDegree_mul_le.trans (by
      rw [natDegree_X, add_comm]; exact Nat.succ_le_succ hD))
  · rintro (_|i)
    · simpa using d.cap_pos.le
    · rw [coeff_C_mul, coeff_X_mul, norm_mul, norm_pow, Int.norm_natCast]
      exact mul_le_mul_of_nonneg_left (hc i) (sq_nonneg _)
  · exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
  · exact dvd_mul_of_dvd_right (dvd_mul_right ..) _
  · unfold L
    rw [Polynomial.map_mul, map_C, _root_.map_pow (algebraMap ℤ K), map_natCast,
      Polynomial.map_mul, map_X, ← mul_sub, ← mul_sub]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hx _) _
  · unfold L
    rw [norm_mul, norm_mul, norm_X, norm_C, norm_pow, one_mul]
    exact mul_le_of_le_one_right (sq_nonneg _) hn
  · rw [hL, q', AlgHom.comp_apply, hval]
  · rw [← d.val_aeval, hval]
    unfold y
    rw [Algebra.smul_def, _root_.map_mul, AlgHom.commutes, _root_.map_pow, map_natCast]
    rfl

/-- Choose a local presentation, scaling and strokes for all lengths. -/
lemma strokes {n} (z : Fin n → ℂ_[p]) (hz : ∀ i, IsAlgebraic K (z i))
    (R : ℕ) (hR : 0 < R) :
    ∃ (d : InterpolationContext p R) (j : ℕ), ∀ J i, Nonempty (d.OffDiagonal J ((p : ℂ_[p]) ^ j * z i)) := by
  obtain ⟨t, g, ht, hlt, hg, he, incl⟩ :=
    OAI.NumberTheory.Padics.exists_integral_generator (Set.range z) (Set.finite_range _) (Set.forall_mem_range.mpr hz)
  let d : InterpolationContext p R := ⟨hR, t, ht, hlt, g, hg, he⟩
  let w (i) : d.F := ⟨z i, incl _ (Set.mem_range_self _)⟩
  have : ∀ᶠ m : ℕ in atTop, ∀ i, ‖(p : d.F) ^ m * w i‖ ≤ ‖d.Pk.coeff 0‖ ^ 1 * d.δ := by
    have hpf : ‖(p : d.F)‖ < 1 := by
      rw [← map_natCast (algebraMap K d.F)]
      change ‖algebraMap K ℂ_[p] p‖ < 1
      rw [norm_algebraMap']
      exact Padic.norm_p_lt_one
    exact eventually_all.mpr fun i =>
      ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hpf).mul_const (w i)).norm.eventually
        (ge_mem_nhds (by
          rw [zero_mul, norm_zero]
          exact mul_pos (pow_pos (norm_pos_iff.mpr d.Pk0) _) d.δ_pos))
  obtain ⟨m, hm⟩ := this.exists
  refine ⟨d, 2 + m, fun J i => ?_⟩
  simpa [w, pow_add, mul_assoc] using d.stroke _ (hm i) J

end InterpolationContext
end OAI.NumberTheory.Transcendence.PadicSchanuel.ArithmeticArcs
