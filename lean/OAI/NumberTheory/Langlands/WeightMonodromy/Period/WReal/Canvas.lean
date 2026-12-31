module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.WReal.WScalar
public import OAI.NumberTheory.Langlands.LocalFieldBasic
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Integral structures with coefficients
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period.WReal

open ArithmeticGeometry.Langlands.FF ArithmeticGeometry.Langlands.Adic TensorProduct Module

variable (p : ℕ) [Fact p.Prime] (K : Type) [NontriviallyNormedField K]
  [NormedAlgebra ℚ_[p] K]

abbrev I := Fin (finrank ℚ_[p] K)

variable [LocalFld K]

lemma basis_exists : ∃ b : Basis (I p K) ℚ_[p] K, (∀ i, ‖b i‖ ≤ 1) ∧
    (∀ i x, ‖x‖ ≤ 1 → ‖b.coord i x‖ ≤ 1) := by
  have : FiniteDimensional ℚ_[p] K := .of_locallyCompactSpace _
  let e : Basis (I p K) ℚ_[p] K := finBasis ..
  have hc : Continuous fun v => e.det v := by
    simp only [Basis.det_apply]
    exact Continuous.matrix_det (continuous_matrix fun i j =>
      (e.coord i).continuous_of_finiteDimensional.comp (continuous_apply j))
  obtain ⟨v, hv, hm⟩ := (isCompact_closedBall 0 1).exists_isMaxOn
    (Metric.nonempty_closedBall.mpr zero_le_one) hc.norm.continuousOn
  have hp : 0 < ‖e.det v‖ := by
    obtain ⟨a, ha, h⟩ := NormedField.exists_norm_lt ℚ_[p] (by positivity : 0 < 1 / (1 + ‖⇑e‖))
    have hmem : a • ⇑e ∈ Metric.closedBall 0 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul]
      rw [lt_div_iff₀ (by positivity)] at h
      nlinarith
    refine lt_of_lt_of_le ?_ (hm hmem)
    change 0 < ‖e.det (fun i => a • e i)‖
    rw [AlternatingMap.map_smul_univ, Basis.det_self, smul_eq_mul, mul_one,
      Finset.prod_const, norm_pow]
    positivity
  obtain ⟨hlin, hspan⟩ := e.is_basis_iff_det.mpr (norm_pos_iff.mp hp).isUnit
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one] at hv
  refine ⟨Basis.mk hlin hspan.ge, by simpa, fun i x hx => ?_⟩
  rw [← mul_le_mul_iff_right₀ hp, mul_one, ← norm_mul, ← smul_eq_mul,
    ← LinearMap.smul_apply, e.det_smul_mk_coord_eq_det_update]
  refine hm (show Function.update v i x ∈ _ from ?_)
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro j
  by_cases h : j = i
  · simpa [h]
  · simpa [h] using hv j

def basis := (basis_exists p K).choose

lemma basis_norm (i) : ‖basis p K i‖ ≤ 1 := (basis_exists p K).choose_spec.1 i

lemma basis_coord (i) {x : K} (hx : ‖x‖ ≤ 1) :
    ‖(basis p K).coord i x‖ ≤ 1 :=
  (basis_exists p K).choose_spec.2 i x hx

variable [Theory]

abbrev Canvas := K ⊗[ℚ_[p]] RingB p

variable {p K}

def coord (i : I p K) : Canvas p K →ₗ[ℚ_[p]] RingB p :=
  (TensorProduct.lid _ _).toLinearMap.comp (((basis p K).coord i).rTensor _)

lemma coord_tmul (i : I p K) (x : K) (b : RingB p) :
    coord i (x ⊗ₜ b) = (basis p K).coord i x • b := by simp [coord]

lemma decompose (x : Canvas p K) :
    ∑ i, basis p K i ⊗ₜ coord i x = x := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add, tmul_add, Finset.sum_add_distrib, hx, hy]
  | tmul x b =>
    simp_rw [coord_tmul, ← smul_tmul, ← sum_tmul]
    rw [show ∑ i, (basis p K).coord i x • basis p K i = x from (basis p K).sum_repr x]

section
omit [LocalFld K]

variable (p) in
abbrev coat : K →+* Canvas p K :=
  (Algebra.TensorProduct.includeLeft (S := ℚ_[p])).toRingHom

variable (K) in
abbrev dye : RingB p →+* Canvas p K :=
  Algebra.TensorProduct.includeRight.toRingHom

abbrev shift (f : RingB p →ₐ[ℚ_[p]] RingB p) : Canvas p K →+* Canvas p K :=
  (Algebra.TensorProduct.map (AlgHom.id ℚ_[p] K) f).toRingHom

lemma shift_tmul (f : RingB p →ₐ[ℚ_[p]] RingB p) (x : K) (b : RingB p) :
    shift f (x ⊗ₜ b) = x ⊗ₜ f b := by simp [shift]

lemma shift_coat (f : RingB p →ₐ[ℚ_[p]] RingB p) (x : K) :
    shift f (coat p x) = coat p x := by simp [shift, coat]

lemma shift_dye (f : RingB p →ₐ[ℚ_[p]] RingB p) (x : RingB p) :
    shift f (dye K x) = dye K (f x) := by simp [shift, dye]
end

lemma coord_shift (f : RingB p →ₐ[ℚ_[p]] RingB p) (i) (x : Canvas p K) :
    coord i (shift f x) = f (coord i x) := by
  induction x using TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [map_add, hx, hy]
  | tmul => rw [shift_tmul, coord_tmul, coord_tmul, map_smul]

/-- Coordinate - wise Gauss depth. -/
def Dark (s : ℝ) (x : Canvas p K) (d : ℝ) : Prop :=
  ∀ i, High s (coord i x) d

namespace Dark

variable {s d e : ℝ} {x y : Canvas p K}

lemma mono (hx : Dark s x d) (h : e ≤ d) : Dark s x e := fun i => (hx i).mono h

lemma rise (hx : Dark s x d) {t : ℝ} (hs : 0 < s) (ht : s ≤ t) :
    Dark t x d := fun i => WReal.rise (hx i) hs ht

lemma zero : Dark s (0 : Canvas p K) d := fun _ => by rw [map_zero]; exact high_zero

lemma add (hx : Dark s x d) (hy : Dark s y d) : Dark s (x + y) d :=
  fun i => by rw [map_add]; exact (hx i).add (hy i)

lemma sub (hx : Dark s x d) (hy : Dark s y d) : Dark s (x - y) d :=
  fun i => by rw [map_sub]; exact (hx i).sub (hy i)

lemma sum {ι : Type*} {t : Finset ι} {f : ι → Canvas p K}
    (hf : ∀ i ∈ t, Dark s (f i) d) : Dark s (∑ i ∈ t, f i) d :=
  fun j => by rw [map_sum]; exact high_sum fun i hi => hf i hi j

lemma tmul {a : K} (ha : ‖a‖ ≤ 1) {b : RingB p} (hb : High s b d) :
    Dark s (a ⊗ₜ b) d := fun i => by
  rw [coord_tmul, High, B.gauss_smul]
  exact (mul_le_of_le_one_left (B.gauss_nonneg ..) (basis_coord p K i ha)).trans hb.le

lemma mul (hx : Dark s x d) (hy : Dark s y e) : Dark s (x * y) (d + e) := by
  rw [← decompose x, ← decompose y, Finset.sum_mul]
  refine sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine sum fun j _ => ?_
  rw [Algebra.TensorProduct.tmul_mul_tmul]
  refine tmul ?_ ((hx i).mul (hy j))
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (basis_norm ..)).trans (basis_norm ..)

lemma dye {b : RingB p} (hb : High s b d) :
    Dark s (dye K b) d :=
  tmul (norm_one (α := K)).le hb

lemma coat {a : K} (ha : ‖a‖ ≤ 1) : Dark s (coat p a) 0 :=
  tmul ha level_one.high

lemma one : Dark s (1 : Canvas p K) 0 := by
  rw [← map_one (WReal.dye K (p := p))]
  exact dye level_one.high

lemma p_pow (n : ℕ) : Dark s ((p : Canvas p K) ^ n) n := by
  rw [← map_natCast (WReal.dye K (p := p)), ← map_pow]
  exact dye (by simpa using level_p.high.pow n)

end Dark

variable {n : Type}

def Dim (s : ℝ) (X : Matrix n n (Canvas p K)) (d : ℝ) : Prop :=
  ∀ i j, Dark s (X i j) d

namespace Dim

open ArithmeticGeometry.Langlands

variable {s d e : ℝ} {X Y Z : Matrix n n (Canvas p K)}

lemma mono (hx : Dim s X d) (h : e ≤ d) : Dim s X e :=
  fun i j => (hx i j).mono h

lemma rise (hx : Dim s X d) {t : ℝ} (hs : 0 < s) (ht : s ≤ t) :
    Dim t X d := fun i j => (hx i j).rise hs ht

lemma zero : Dim s (0 : Matrix n n (Canvas p K)) d := fun _ _ => Dark.zero
lemma add (hx : Dim s X d) (hy : Dim s Y d) : Dim s (X + Y) d :=
  fun i j => (hx i j).add (hy i j)
lemma sub (hx : Dim s X d) (hy : Dim s Y d) : Dim s (X - Y) d :=
  fun i j => (hx i j).sub (hy i j)

lemma sum {ι : Type*} {t : Finset ι} {f : ι → Matrix n n (Canvas p K)}
    (hf : ∀ i ∈ t, Dim s (f i) d) : Dim s (∑ i ∈ t, f i) d :=
  fun j k => by rw [Matrix.sum_apply]; exact Dark.sum fun i hi => hf i hi j k

lemma trans (hx : Dim s (X - Y) d) (hy : Dim s (Y - Z) d) : Dim s (X - Z) d := by
  simpa using hx.add hy
lemma symm (hx : Dim s (X - Y) d) : Dim s (Y - X) d := by simpa using zero.sub hx
lemma refl : Dim s (X - X) d := by rw [sub_self]; exact zero

lemma smul {a : Canvas p K} (ha : Dark s a d) (hx : Dim s X e) :
    Dim s (a • X) (d + e) := fun i j => ha.mul (hx i j)

lemma one [DecidableEq n] : Dim s (1 : Matrix n n (Canvas p K)) 0 :=
  fun _ _ => by rw [Matrix.one_apply]; split; exact Dark.one; exact Dark.zero

variable [Fintype n]

lemma mul (hx : Dim s X d) (hy : Dim s Y e) : Dim s (X * Y) (d + e) :=
  fun i j => Dark.sum fun k _ => (hx i k).mul (hy k j)

lemma pow [DecidableEq n] (hx : Dim s X 0) (i : ℕ) : Dim s (X ^ i) 0 := by
  induction i with
  | zero => rw [pow_zero]; exact one
  | succ i ih => rw [pow_succ]; simpa using ih.mul hx

open Filter

lemma scale (X : Matrix n n (Canvas p K)) (s d : ℝ) :
    ∀ᶠ k : ℕ in atTop, Dim s ((p : Canvas p K) ^ k • X) d := by
  have : ∀ᶠ k : ℕ in atTop, Dim s X (d - k) := by
    simp only [Dim, Dark, eventually_all]
    intro i j l
    obtain ⟨e, he⟩ := exists_le_pRad p (B.gauss s (coord l (X i j)))
    obtain ⟨m, hm⟩ := exists_nat_ge (d - e)
    filter_upwards [eventually_ge_atTop m] with k hk
    have : (m : ℝ) ≤ k := by exact_mod_cast hk
    exact High.mono he (by linarith)
  filter_upwards [this] with k hk
  simpa using smul (Dark.p_pow k) hk

end Dim
end OAI.NumberTheory.Langlands.WeightMonodromy.Period.WReal

