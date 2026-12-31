module

public import OAI.NumberTheory.Langlands.Ainf
public import OAI.NumberTheory.Langlands.Cp.SenBasic
public import OAI.ArithmeticGeometry.Langlands.Sen.Zeta
public import OAI.ArithmeticGeometry.Langlands.Depth

import Mathlib.Algebra.Category.Grp.Injective

/-!
# The tilt of Cp

Coherent choices of rational powers of p; cyclotomic element and kernel generator.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands

open ArithmeticGeometry.Langlands

private theorem exists_scale_generic (K : Type) [Field K] [IsAlgClosed K] (x : Kˣ) :
    ∃ f : ℚ →ₗ[ℤ] Additive Kˣ, (f 1).toMul = x := by
  let : DivisibleBy (Additive Kˣ) ℕ := by
    apply divisibleByOfSMulRightSurj
    intro n hn y
    obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (y.toMul : K) (Nat.pos_of_ne_zero hn)
    have h : a ≠ 0 := by rintro rfl; rw [zero_pow hn] at ha; exact y.toMul.ne_zero ha.symm
    exact ⟨Additive.ofMul (.mk0 a h), congrArg Additive.ofMul (Units.ext ha)⟩
  let := AddGroup.divisibleByIntOfDivisibleByNat (Additive Kˣ)
  let := (Module.Baer.of_divisible (Additive Kˣ)).injective
  obtain ⟨f, hf⟩ := Module.Injective.out (Algebra.linearMap ℤ ℚ) Int.cast_injective
    (LinearMap.toSpanSingleton _ _ (Additive.ofMul x))
  exact ⟨f, by simpa using congrArg Additive.toMul (hf 1)⟩

variable (p : ℕ) [Fact p.Prime]

/-- Rational powers of p in the algebraic closure. -/
def scaleLinear : ℚ →ₗ[ℤ] Additive (QpBar p)ˣ :=
  (exists_scale_generic _ (.mk0 (p : QpBar p) (by exact_mod_cast (Fact.out : p.Prime).ne_zero))).choose

namespace QpBar

/-- Rational powers of p in the algebraic closure. -/
public def scale (q : ℚ) : QpBar p := (scaleLinear p q).toMul

public section

@[simp] lemma scale_one : scale p 1 = p := by
  exact congrArg Units.val (exists_scale_generic (QpBar p)
    (.mk0 (p : QpBar p) (by exact_mod_cast (Fact.out : p.Prime).ne_zero))).choose_spec

@[simp] lemma scale_zero : scale p 0 = 1 := by unfold scale; rw [map_zero]; rfl

lemma scale_add (r s : ℚ) : scale p (r+s) = scale p r * scale p s := by
  unfold scale; rw [map_add]; rfl

lemma scale_mul_nat (r : ℚ) (n : ℕ) : scale p (r*n) = scale p r ^ n := by
  unfold scale; rw [mul_comm, ← nsmul_eq_mul, map_nsmul]; rfl

lemma scale_mul_int (r : ℚ) (n : ℤ) : scale p (r*n) = scale p r ^ n := by
  unfold scale
  rw [mul_comm, ← zsmul_eq_mul, map_zsmul]
  exact Units.val_zpow_eq_zpow_val ..

private lemma norm_p_aux : ‖(p : QpBar p)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (QpBar p)), norm_algebraMap, norm_one,
    mul_one, Padic.norm_p]


@[simp] lemma norm_scale (q : ℚ) : ‖scale p q‖ = pRad p q := by
  apply pow_left_inj₀ (norm_nonneg _) (pRad_nonneg p _) q.den_nz |>.mp
  have h : (q : ℝ) * q.den = q.num := by exact_mod_cast q.mul_den_eq_num
  rw [← norm_pow, ← scale_mul_nat, q.mul_den_eq_num, ← one_mul (q.num : ℚ),
    scale_mul_int, scale_one, norm_zpow, norm_p_aux]
  unfold pRad
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg p), neg_mul, h,
    Real.rpow_neg (Nat.cast_nonneg p), Real.rpow_intCast, inv_zpow]

end
end QpBar

namespace Tilt

/-- Rational powers of p-flat in the tilt. -/
@[expose] public def scale (q : ℚ) : Tilt p (Cp p) where
  val n := algebraMap _ _ (QpBar.scale p (q / p ^ n))
  val_pow_p n := by
    have : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    rw [← map_pow, ← QpBar.scale_mul_nat, pow_succ]
    congr 2
    field_simp

@[expose] public section

lemma val_scale (q : ℚ) (n : ℕ) :
    (scale p q).val n = algebraMap _ _ (QpBar.scale p (q / p ^ n)) := rfl

@[simp] lemma sharp_scale (q : ℚ) :
    (scale p q).sharp = algebraMap _ _ (QpBar.scale p q) := by
  change (scale p q).val 0 = _
  rw [val_scale, pow_zero, div_one]

@[simp] lemma scale_zero : scale p 0 = 1 := by ext; simp [val_scale]

lemma scale_add (r s : ℚ) : scale p (r+s) = scale p r * scale p s := by
  ext; simp [val_scale, add_div, QpBar.scale_add]

@[simp] lemma norm_scale (q : ℚ) : ‖scale p q‖ = pRad p q := by
  rw [← norm_sharp, sharp_scale, norm_algebraMap, norm_one, mul_one, QpBar.norm_scale]

lemma depth_scale (q : ℚ) : Depth p (scale p q) q := norm_scale p q

lemma norm_scale_one : ‖scale p 1‖ = (p : ℝ)⁻¹ := by
  rw [norm_scale]; simp [pRad, Real.rpow_neg (Nat.cast_nonneg p)]

/-- Compatible roots of p. -/
def pFlat : unitBall (Tilt p (Cp p)) :=
  ⟨scale p 1, by
    rw [mem_unitBall, norm_scale, Rat.cast_one]
    exact ((pRad_strictAnti p).antitone zero_le_one).trans (pRad_zero p).le⟩

lemma scale_one : scale p 1 = (pFlat p : Tilt p (Cp p)) := rfl

@[simp] lemma sharp_pFlat : sharp (pFlat p).val = p := by simp [pFlat]

@[simp] lemma norm_pFlat : ‖pFlat p‖ = (p : ℝ)⁻¹ := norm_scale_one p

instance : Perfectoid p (Cp p) where
  approx x _ := by
    obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq x (Fact.out : p.Prime).pos
    exact ⟨y, by rw [hy, sub_self, norm_zero]; positivity⟩
  deep := by
    have h : scale p 1 ≠ 0 := norm_pos_iff.mp (by rw [norm_scale]; exact pRad_pos p _)
    refine ⟨.mk0 _ h, norm_scale_one p, ?_⟩
    rw [Units.val_inv_eq_inv_val, norm_inv, Units.val_mk0, norm_scale_one, inv_inv]

open Sen

/-- Compatible primitive roots of unity. -/
def eps : unitBall (Tilt p (Cp p)) :=
  ⟨⟨fun n => algebraMap _ _ (zeta p n), fun n => by rw [← map_pow, zeta_succ_pow]⟩,
    by rw [mem_unitBall, ← norm_val_zero]; simp⟩

lemma val_eps (n : ℕ) :
    (eps p).val.val n = algebraMap _ _ (zeta p n) := rfl

@[simp] lemma sharp_eps : sharp (eps p).val = 1 := by
  change (eps p).val.val 0 = _
  rw [val_eps, zeta_zero, map_one]

@[simp] lemma norm_eps : ‖eps p‖ = 1 := by
  change ‖(eps p).val‖ = _
  rw [← norm_sharp, sharp_eps, norm_one]

/-- p-th root of eps. -/
def epsRoot : unitBall (Tilt p (Cp p)) :=
  (AG.pfrobEquiv _ p).symm (eps p)

@[simp] lemma epsRoot_pow : epsRoot p ^ p = eps p :=
  (AG.pfrobEquiv _ p).apply_symm_apply _

@[simp] lemma sharp_epsRoot : sharp (epsRoot p).val = algebraMap _ _ (zeta p 1) := by
  change (epsRoot p).val.val 0 = _
  have e : (epsRoot p).val ^ p = (eps p).val := congrArg Subtype.val (epsRoot_pow p)
  rw [← val_pow_p, ← val_pow, e, val_eps]

end
end Tilt

@[expose] public section

/-- The basic Ainf ring over Cp. -/
abbrev AinfC := Ainf p (Cp p)

namespace Ainf

/-- Cyclotomic generator of the theta ideal. -/
def xi : AinfC p :=
  ∑ i ∈ Finset.range p, (WittVector.teichmuller p (Tilt.epsRoot p)) ^ i

lemma xi_mul : xi p * (WittVector.teichmuller p (Tilt.epsRoot p) - 1) =
    WittVector.teichmuller p (Tilt.eps p) - 1 := by
  unfold xi
  rw [geom_sum_mul, ← map_pow, Tilt.epsRoot_pow]

@[simp] lemma theta_xi : theta p (Cp p) (xi p) = 0 := by
  have hz : Sen.zeta p 1 ≠ 1 := (Sen.zeta_primitive p 1).ne_one
    (by simpa using (Fact.out : p.Prime).one_lt)
  apply Subtype.ext
  have t := congrArg (fun x => (theta p (Cp p) x : Cp p)) (xi_mul p)
  simpa [sub_eq_zero, hz] using t

end Ainf

-- Cache instance to speed downstream instance synthesis and definitional equality checks.
instance AinfC.instCommRing : CommRing (AinfC p) := inferInstance

end
end OAI.NumberTheory.Langlands
