module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.FlatVolume
import OAI.NumberTheory.Transcendence.MixedTate.Rankin.Growth

@[expose] public section
noncomputable section

open UpperHalfPlane CongruenceSubgroup
open scoped ComplexConjugate MatrixGroups

namespace OAI.NumberTheory.Transcendence.MixedTate.Kernel

open Analytic Form Elliptic KCover

/-- Sign for shuffle and moving past the base differential. -/
def signVolume (m : ℕ) : ℚ :=
  (-1)^m * (-1)^m.choose 2

theorem signVolume_ne (m : ℕ) : signVolume m ≠ 0 := by simp [signVolume]

variable {M m : ℕ}

/-! ## The contraction calculation -/

private theorem interleave {X : Type*} [TopologicalSpace X] [Plots X]
    (x y : Fin m → Form X) (hx : ∀ i, (x i).HasDeg 1) (hy : ∀ i, (y i).HasDeg 1) :
    tupleProd x * tupleProd y = (-1 : ℂ)^m.choose 2 • tupleProd (fun i => x i * y i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [tupleProd_succ x, tupleProd_succ y, tupleProd_succ, mul_assoc,
      ← mul_assoc (tupleProd _), (hasDeg_tupleProd (fun i => hx i.succ)).comm (hy 0),
      smul_mul_assoc, mul_assoc (y 0), ih _ _ (fun i => hx i.succ) (fun i => hy i.succ),
      show (m+1).choose 2 = m.choose 1 + m.choose 2 by rw [Nat.choose]]
    simp [pow_add, mul_assoc, smul_smul]

/-- Conjugate vertical factor. -/
private def vertical (i : Fin m) : Form (KCover m) :=
  base m (bar zForm) * dX i 0 + dX i 1

private theorem verticalDeg (i : Fin m) : (vertical i).HasDeg 1 :=
  ((baseDeg zDeg.bar).mul (XDeg ..).d).add (XDeg ..).d

private theorem bar_base (a : Form ℍ) : bar (base m a) = base m (bar a) :=
  bar_pull _

private theorem bar_vol (m : ℕ) :
    bar (vol m) = base m (bar dz) * tupleProd vertical := by
  rw [vol, map_mul, map_tupleProd, bar_base]
  apply tupleProd_congr_after
  · intro i
    simpa only [map_mul, map_add, bar_base, bar_dX, vertical] using congrArg bar (dz_dt i)
  · exact fun i => ⟨_, (baseDeg dzDeg.bar).comm_one (vertical i)⟩

def factor (j : Fin 2) : Form ℍ :=
  if j = 0 then 1 else -bar zForm

def many (b : Rankin.Bits m) : Form ℍ :=
  tupleProd fun i => factor (b i)

private theorem factorDeg (j : Fin 2) : (factor j).HasDeg 0 := by
  unfold factor
  split
  · exact hasDeg_one
  · exact zDeg.bar.neg

private theorem manyDeg (b : Rankin.Bits m) : (many b).HasDeg 0 := by
  rw [← mul_zero (m : ℤ)]
  exact hasDeg_tupleProd fun i => factorDeg _

private theorem dX_vertical (i : Fin m) (j : Fin 2) :
    dX i j * vertical i = base m (factor j) * ν i := by
  rw [vertical, ν, mul_add, ← mul_assoc, ← (baseDeg zDeg.bar).comm_zero (dX i j),
    mul_assoc]
  have h (k : Fin 2) : (dX i k).HasDeg 1 := (XDeg ..).d
  fin_cases j
  · change base m _ * (dX i 0 * dX i 0) + dX i 0 * _ = base m 1 * _
    rw [(h 0).mul_self_odd (by decide), map_one, one_mul, mul_zero, zero_add]
  · change base m _ * (dX i 1 * dX i 0) + dX i 1 * dX i 1 = base m (-bar zForm) * _
    rw [(h 1).mul_self_odd (by decide), (h 1).comm (h 0)]
    simp

private theorem slot (b : Rankin.Bits m) (a g : Form ℍ) (hg : g.HasDeg 1) :
    (base m a * tupleProd (fun i => dX i (b i))) * (base m g * tupleProd vertical) =
      (signVolume m : ℂ) • (base m (a * many b * g) * area m) := by
  have hx (i) : (dX i (b i)).HasDeg 1 := (XDeg ..).d
  rw [mul_assoc, ← mul_assoc (tupleProd _), (hasDeg_tupleProd hx).comm (baseDeg hg),
    smul_mul_assoc, mul_assoc (base m g), interleave _ _ hx verticalDeg]
  simp only [dX_vertical]
  rw [tupleProd_mul _ _ (fun _ _ => (baseDeg (factorDeg _)).comm_zero _),
    mul_assoc a, (manyDeg b).comm_zero g]
  simp [signVolume, smul_smul, area, mul_assoc, many, map_tupleProd]

variable [NeZero M] (m) (R S : Rows M)

/-- Contract `P_R` with conjugate Eisenstein coefficients for `S`. -/
def contracted : Form ℍ :=
  (∑ b, K m R b * many b) * bar (F m S)

theorem contractedDeg : (contracted m R S).HasDeg 0 :=
  (hasDeg_sum fun b _ => (KDeg ..).mul (manyDeg b)).mul (FDeg ..).bar

def coeff (z : ℂ) :=
  Rankin.contracted m R.r R.s z * conj (Rankin.eis m S.r S.s z)

theorem value_contracted (z) : (contracted m R S).value z = coeff m R S z := by
  have hf (j : Fin 2) : (factor j).value z = if j = 0 then 1 else -conj (z : ℂ) := by
    unfold factor; split <;> simp
  simp only [contracted, value_mul, value_sum, value_K, value_bar, value_F, many,
    value_tupleProd _ (show z ∈ (⊤ : TopologicalSpace.Opens ℍ) from trivial), hf,
    coeff, Rankin.contracted]

theorem growth_coeff : Rankin.PolyBound (coeff m R S) :=
  (Rankin.PolyBound.poly_contracted m R.hr R.hs).mul (S.props m).polyBound.conj

theorem contraction :
    P m R * bar (E m S) =
      (signVolume m : ℂ) • (base m (contracted m R S * bar dz) * area m) := by
  rw [E, map_mul, bar_base, bar_vol, ← mul_assoc (base m _), ← map_mul,
    contracted, mul_assoc (∑ _, _), P, total_apply]
  simp only [Finset.sum_mul, map_sum, Finset.smul_sum]
  exact Finset.sum_congr rfl fun b _ => slot b _ _ ((FDeg ..).bar.mul dzDeg.bar)

/-! ## The base form -/

def beta : Form ℍ :=
  (-1 : ℂ)^m • bar (contracted m S R * bar dz) + contracted m R S * bar dz

theorem betaDeg : (beta m R S).HasDeg 1 :=
  (((contractedDeg ..).mul dzDeg.bar).bar.smul _).add ((contractedDeg ..).mul dzDeg.bar)

theorem beta_eqn :
    P m R * bar (E m S) + (-1 : ℂ)^(m+1) • (E m R * P m S) =
      (signVolume m : ℂ) • (base m (beta m R S) * area m) := by
  have h := congrArg bar (contraction m S R)
  rw [map_mul, bar_smul, map_mul, bar_base, bar_area, bar_P, bar_bar, map_ratCast] at h
  have he : Even ((m+1) * m) := by rw [Nat.even_mul, Nat.even_add_one]; tauto
  rw [beta, contraction, map_add, add_mul, smul_add, add_comm]
  congr 1
  rw [map_smul, smul_mul_assoc, smul_comm, ← h,
    (EDeg ..).comm (PDeg ..), ← Nat.cast_add_one, ← Nat.cast_mul, zpow_natCast, he.neg_one_pow]
  simp [pow_succ]

def dCoeff (z : ℂ) : ℂ := (-1)^m * conj (coeff m S R z)

theorem growth_dCoeff : Rankin.PolyBound (dCoeff m R S) :=
  (Rankin.PolyBound.const _).mul (growth_coeff ..).conj

theorem eval_beta {z : ℂ} (hz : 0 < z.im) :
    (beta m R S).eval ofComplex z =
      dCoeff m R S z • Ext.ι (ContinuousLinearMap.id ℝ ℂ) +
      coeff m R S z • Ext.ι Complex.conjCLE.toContinuousLinearMap := by
  have h : Tests ⊤ ofComplex z := .top (regAt_ofComplex hz)
  have h' : dz.eval ofComplex z = Ext.ι (ContinuousLinearMap.id ℝ ℂ) := by
    rw [dz, zDeg.eval_d_deg_zero h, show zForm.value = _ from funext value_zForm,
      (eventuallyEq_coe_comp_ofComplex hz).fderiv_eq, fderiv_id]
  have e : Cov.bar (ContinuousLinearMap.id ℝ ℂ) =
      Complex.conjCLE.toContinuousLinearMap := by
    ext x
    simp only [Cov.bar_apply]
    rfl
  rw [beta, map_mul, bar_bar, eval_add, eval_smul, eval_mul, eval_mul,
    (contractedDeg ..).bar.eval_deg_zero h.smoothAt,
    (contractedDeg ..).eval_deg_zero h.smoothAt, value_bar,
    value_contracted, value_contracted, show (ofComplex z : ℂ) = z from
      (eventuallyEq_coe_comp_ofComplex hz).self_of_nhds,
    eval_bar, h', Ext.bar_ι, e, dCoeff,
    ← Algebra.smul_def, ← Algebra.smul_def, smul_smul]

/-- Product primitive rule. -/
theorem productRule {X : Type*} [TopologicalSpace X] [Plots X] {p q a b a' b' : Form X}
    (ca : d a = 0) (cb : d b' = 0) (deg : a.HasDeg (m+1))
    (hp : d p = a - a') (hq : d q = b - b') :
    d (p * b' + (-1 : ℂ)^(m+1) • (a * q)) = a * b - a' * b' := by
  rw [map_add, map_smul, d_mul, hp, cb, d_mul, ca, hq, deg.sign_eq]
  rw [← Nat.cast_add_one, zpow_natCast, zero_mul, mul_zero, zero_add, add_zero,
    smul_mul_assoc, smul_smul, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul, sub_mul, mul_sub]
  abel

theorem d_beta : d (beta m R S) = 0 := by
  apply base_area_zero (m := m)
  have h := congrArg d (beta_eqn m R S).symm
  rw [map_smul, d_mul, d_base, d_area, mul_zero, add_zero, productRule m (d_E ..)
    (by rw [d_bar, d_E, map_zero]) (EDeg ..) (d_P ..) (d_P ..), E_mul, ← map_mul,
    E_mul, map_zero, sub_self] at h
  exact (smul_eq_zero_iff_right (Rat.cast_ne_zero.mpr (signVolume_ne _))).mp h

theorem pull_beta (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma1 M) :
    mobiusPull γ (beta m R S) = beta m R S := by
  apply base_area_cancel (m := m)
  let g := diamond m γ
  have h := congrArg g.pull (beta_eqn m R S).symm
  have e : g.pull (bar (E m S)) = bar (E m S) :=
    Eq.trans (bar_pull _).symm (congrArg bar (g.pull_E (S.slash hγ)))
  rw [map_smul, map_mul, g.pull_base, g.pull_area,
    map_add, map_mul, map_smul, map_mul, e,
    g.pull_P (R.slash hγ), g.pull_E (R.slash hγ), g.pull_P (S.slash hγ), beta_eqn] at h
  exact smul_right_injective _ (Rat.cast_ne_zero.mpr (signVolume_ne _)) h

end OAI.NumberTheory.Transcendence.MixedTate.Kernel
