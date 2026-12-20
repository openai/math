module
public import OAI.NumberTheory.ShaFiniteness.Op.Rat
public import OAI.NumberTheory.ShaFiniteness.Op.Exponent

/-! # Prime powers for operators -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits NSA Growth

open Op

variable {K : Type} [Field K] [NumberField K]
variable (n : ℕˢ) (p : Nat.Primes) (d e : ℝ)

theorem qScalar_ne_zero : (qScalar n p d : Hy K) ≠ 0 := by
  unfold qScalar
  standardize
  exact zpow_ne_zero _ (by exact_mod_cast p.property.ne_zero)

@[simp] theorem qScalar_zero : (qScalar n p 0 : Hy K) = 1 := by
  unfold qScalar
  have h := map_zero (qExponent n p)
  standardize with h
  rw [h]
  exact zpow_zero _

theorem qScalar_add : (qScalar n p (d+e) : Hy K) = qScalar n p d * qScalar n p e := by
  unfold qScalar
  have h := map_add (qExponent n p) d e
  standardize with h
  rw [h]
  exact zpow_add₀ (by exact_mod_cast p.property.ne_zero) _ _

theorem qScalar_neg : (qScalar n p (-d) : Hy K) = (qScalar n p d)⁻¹ := by
  unfold qScalar
  have h := map_neg (qExponent n p) d
  standardize with h
  rw [h]
  exact zpow_neg _ _

private theorem exp_zpow_log (p : Nat.Primes) (k : ℤ) :
    Real.exp ((k : ℝ)*Real.log p.val) = (p.val : ℝ)^k := by
  have hp : 0 < (p.val : ℝ) := by exact_mod_cast p.property.pos
  rw [←Real.log_zpow, Real.exp_log (zpow_pos hp _)]

theorem qScalar_arch :
    ★[x := (qScalar n p d : Hy K), c := qLog n p d](∀ v : Arch K, ‖v x‖ = Real.exp c) := by
  unfold qScalar qLog
  standardize
  intro v
  rw [exp_zpow_log, map_zpow₀, map_natCast, norm_zpow, Complex.norm_natCast]

theorem vn_qScalar (v : FinEmb K p) :
    vn v (qScalar n p d) = hexp (-qLog n p d) := by
  unfold qScalar qLog
  standardize
  rw [Real.exp_neg, exp_zpow_log, map_zpow₀, map_natCast, norm_zpow, cp_norm_p, inv_zpow]

theorem cp_unit_other (p q : Nat.Primes) (h : p ≠ q) : ‖(p.val : Cp q)‖ = 1 :=
  cp_norm_nat_unit.mpr fun hd => h (Subtype.ext
    ((Nat.prime_dvd_prime_iff_eq q.property p.property).mp hd).symm)

theorem vn_qScalar_other {q : Nat.Primes} (v : FinEmb K q) (h : p ≠ q) :
    vn v (qScalar n p d) = 1 := by
  unfold qScalar
  standardize
  rw [map_zpow₀, map_natCast, norm_zpow, cp_unit_other p q h, one_zpow]

theorem qScalar_archBdd : archBdd (qScalar n p d : Hy K) (qLog n p d) := by
  have h := qScalar_arch (K := K) n p d
  standardize with h
  exact fun v => (h v).le

theorem qScalar_hIntegral {n : ℕˢ} (hn : 1 ≺ (n : ℝˢ)) (p : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) :
    hIntegral (qScalar n p d : Hy K) := by
  have h := qExponent_nonneg hn p hd
  unfold qScalar
  standardize with h
  rw [←Int.toNat_of_nonneg h, zpow_natCast]
  exact (isIntegral_natCast _).pow _

namespace Op

variable {S : NSA.Obj.{0}} {G : Type} [Group G] [HIdx S]

@[simp] theorem scalar_qpow : (qpow n p d : Op S K G).Scalar := scalar_scalar _

@[simp] theorem pure_qpow : (qpow n p d : Op S K G).Pure := pure_scalar _

theorem qpow_commute (A : Op S K G) : Commute (qpow n p d) A := scalar_commute _ _

@[simp] theorem qpow_zero : qpow n p 0 = (1 : Op S K G) := by simp [qpow]

theorem qpow_add : qpow n p (d+e) = (qpow n p d * qpow n p e : Op S K G) := by
  simp [qpow, qScalar_add, scalar_mul]

@[simp] theorem qpow_neg_mul : qpow n p (-d) * qpow n p d = (1 : Op S K G) := by
  rw [←qpow_add]; simp

@[simp] theorem qpow_mul_neg : qpow n p d * qpow n p (-d) = (1 : Op S K G) := by
  rw [←qpow_add]; simp

@[simp] theorem qpow_left_neg (A : Op S K G) :
    qpow n p (-d) * (qpow n p d * A) = A := by rw [←mul_assoc, qpow_neg_mul, one_mul]

@[simp] theorem qpow_left_neg' (A : Op S K G) :
    qpow n p d * (qpow n p (-d) * A) = A := by rw [←mul_assoc, qpow_mul_neg, one_mul]

theorem integralAt_qpow_other {q : Nat.Primes} (v : FinEmb K q) (h : p ≠ q) :
    (qpow n p d : Op S K G).IntegralAt v :=
  integralAt_scalar (vn_qScalar_other n p d v h).le

theorem bdd_qpow : (qpow n p d : Op S K G).Bdd (qLog n p d) :=
  bdd_scalar (qScalar_archBdd ..)

theorem logHouse_qpow [Nonempty S] :
    (qpow n p d : Op S K G).logHouse = max 0 (qLog n p d) := by
  let Q := (qpow n p d : Op S K G)
  refine le_antisymm (logHouse_le_iff.mpr ⟨le_max_left ..,
    (bdd_qpow ..).mono (le_max_right ..)⟩) (max_le Q.logHouse_nonneg ?_)
  have h := bdd_scalar_iff.mp Q.bdd_logHouse
  have e := qScalar_arch (K := K) n p d
  standardize with h e
  obtain ⟨v⟩ : Nonempty (Arch K) := inferInstance
  exact Real.exp_le_exp.mp ((e v).symm.le.trans (h v))

variable [Fits S n]

theorem integral_qpow {d : ℝ} (hd : 0 ≤ d) : (qpow n p d : Op S K G).Integral :=
  integral_scalar (qScalar_hIntegral (Fits.large S) p hd)

theorem good_qpow {d : ℝ} (hd : 0 ≤ d) : (qpow n p d : Op S K G).Good n :=
  ((bdd_qpow n p d).good (pure_qpow ..).supp (integral_qpow n p hd)
    (qLog_hasSt (Fits.large S) p d) hd).1

theorem cost_qpow_max [Nonempty S] : (qpow n p d : Op S K G).cost n = max 0 d := by
  rw [cost, logHouse_qpow, ←max_div_div_right (cast_nonneg n), zero_div]
  exact (HasSt.zero.max (qLog_hasSt (Fits.large S) p d)).sts_eq

theorem cost_qpow [Nonempty S] {d : ℝ} (hd : 0 ≤ d) :
    (qpow n p d : Op S K G).cost n = d := by rw [cost_qpow_max, max_eq_right hd]

@[simp] theorem rat_qpow : (qpow n p d : Op S K G).Rat n := by
  rcases le_total 0 d with hd|hd
  · exact (good_qpow n p hd).rat
  · rw [←neg_neg d, qpow, qScalar_neg]
    exact (good_qpow n p (neg_nonneg.mpr hd)).rat.inv

end Op
end OAI.NumberTheory.ShaFiniteness
