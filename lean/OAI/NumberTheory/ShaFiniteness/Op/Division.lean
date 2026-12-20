module
public import OAI.NumberTheory.ShaFiniteness.Op.Power
public import OAI.NumberTheory.ShaFiniteness.Op.VPlace
public import OAI.NumberTheory.RankCircuits.MW.StdFinite

/-! # Divisibility and division -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.ShaFiniteness.Op
open OAI.NumberTheory.RankCircuits NSA Growth

variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
variable {A B : Op S K G}

variable [NumberField K] {n : ℕˢ} {p : Nat.Primes} {v w : FinEmb K p} {d e : ℝ}

theorem IntegralAt.congr (h : A.IntegralAt v) (he : VPlace.mk v = VPlace.mk w) :
    A.IntegralAt w := by
  standardize with h
  intro i j g
  rw [← VPlace.mk_eq_mk.mp he]
  exact h ..

theorem DivAt.congr (h : A.DivAt n v d) (he : VPlace.mk v = VPlace.mk w) : A.DivAt n w d :=
  IntegralAt.congr h he

@[simp] theorem divAt_zero : (0 : Op S K G).DivAt n v d := by simp [DivAt]

@[simp] theorem divAt_zero_iff : A.DivAt n v 0 ↔ A.IntegralAt v := by simp [DivAt]

theorem DivAt.add (h : A.DivAt n v d) (k : B.DivAt n v d) : (A+B).DivAt n v d := by
  rw [DivAt, mul_add]; exact IntegralAt.add h k

theorem DivAt.neg (h : A.DivAt n v d) : (-A).DivAt n v d := by
  rw [DivAt, mul_neg]; exact IntegralAt.neg h

theorem DivAt.sub (h : A.DivAt n v d) (k : B.DivAt n v d) : (A-B).DivAt n v d := by
  rw [DivAt, mul_sub]; exact IntegralAt.sub h k

theorem DivAt.mul (h : A.DivAt n v d) (k : B.DivAt n v e) : (A*B).DivAt n v (d+e) := by
  rw [DivAt, neg_add, qpow_add, mul_assoc, (qpow_commute n p _ A).left_comm B, ←mul_assoc]
  exact IntegralAt.mul h k

theorem DivAt.mul_left (h : B.DivAt n v d) (k : A.IntegralAt v) : (A*B).DivAt n v d := by
  simpa using (divAt_zero_iff.mpr k).mul h

theorem DivAt.mul_right (h : A.DivAt n v d) (k : B.IntegralAt v) : (A*B).DivAt n v d := by
  simpa using h.mul (divAt_zero_iff.mpr k)

@[simp] theorem divAt_qpow : (qpow n p d : Op S K G).DivAt n v d := by simp [DivAt]

theorem divAt_qpow_mul : (qpow n p e * A).DivAt n v d ↔ A.DivAt n v (d-e) := by
  rw [DivAt, DivAt, ←mul_assoc, ←qpow_add, neg_sub]; ring_nf

theorem DivAt.mono [Fits S n] (h : A.DivAt n v d) (he : e ≤ d) : A.DivAt n v e := by
  rw [DivAt, show -e = d-e + -d by ring, qpow_add, mul_assoc]
  exact ((integral_qpow n p (sub_nonneg.mpr he)).integralAt v).mul h

theorem DivAt.integralAt [Fits S n] (h : A.DivAt n v d) (hd : 0 ≤ d) : A.IntegralAt v :=
  divAt_zero_iff.mp (h.mono hd)

theorem vn_mul (v : FinEmb K p) (x y : Hy K) : vn v (x*y) = vn v x * vn v y := by
  standardize; rw [map_mul, norm_mul]

private theorem vn_div (x : Hy K) :
    vn v (qScalar n p (-d) * x) ≤ 1 ↔ vn v x ≤ hexp (-qLog n p d) := by
  rw [vn_mul, vn_qScalar, qLog_neg, neg_neg]
  standardize
  rw [Real.exp_neg, ←one_div, le_div_iff₀ (Real.exp_pos _), mul_comm]

theorem divAt_iff :
    A.DivAt n v d ↔ ∀ i j g, vn v (A.coeff i j g) ≤ hexp (-qLog n p d) := by
  simp only [DivAt, integralAt_iff, qpow, coeff_scalar_mul, vn_div]

theorem scalar_divAt_iff [Nonempty S] {x : Hy K} :
    (scalar x : Op S K G).DivAt n v d ↔ vn v x ≤ hexp (-qLog n p d) := by
  rw [DivAt, qpow, ←scalar_mul, integralAt_scalar_iff, vn_div]

private theorem all_v {x : Hy K} (h : ∀ v : FinEmb K p, vn v x ≤ 1) :
    ∀ v : Hy (FinEmb K p), ★(‖v x‖ ≤ 1) := by
  intro v
  obtain ⟨w,rfl⟩ := MW.StdFinite.surj v
  have hw := h w
  standardize with hw; exact hw

private theorem hIntegral_div {x : Hy K} (h : hIntegral x)
    (hv : ∀ v : FinEmb K p, vn v (qScalar n p d * x) ≤ 1) :
    hIntegral (qScalar n p d * x) := by
  have hall := all_v hv
  unfold qScalar at hall ⊢
  standardize with h hall
  apply integral_of_fin
  intro q v
  by_cases he : p = q
  · subst q; exact hall v
  rw [map_mul, norm_mul, map_zpow₀, map_natCast, norm_zpow, cp_unit_other p q he, one_zpow,
    one_mul]
  exact finEmb_norm_le_one v ⟨_,h⟩

theorem Integral.div (h : A.Integral) (hv : ∀ v : FinEmb K p, A.DivAt n v d) :
    (qpow n p (-d) * A).Integral := by
  refine integral_iff.mpr fun i j g => ?_
  rw [qpow, coeff_scalar_mul]
  exact hIntegral_div (integral_iff.mp h i j g)
    (fun v => (vn_div _).mpr (divAt_iff.mp (hv v) i j g))

theorem Bdd.good_le [Fits S n] {x : ℝˢ} {b c : ℝ} (h : A.Bdd x) (hs : A.FiniteSupport)
    (hi : A.Integral) (hx : HasSt (x / n) b) (hc : 0 ≤ c) (he : b ≤ c) :
    A.Good n ∧ A.cost n ≤ c := by
  have hx' : HasSt (max x 0 / n) (max b 0) := by
    rw [← max_div_div_right (cast_nonneg n), zero_div]
    exact hx.max HasSt.zero
  obtain ⟨g, h⟩ := (h.mono (le_max_left ..)).good hs hi hx' (le_max_right ..)
  exact ⟨g, h.trans (max_le he hc)⟩

theorem Good.div_cost [Fits S n] (h : A.Good n) (hv : ∀ v : FinEmb K p, A.DivAt n v d)
    {c : ℝ} (hc : 0 ≤ c) (he : A.cost n ≤ d+c) :
    (qpow n p (-d) * A).Good n ∧ (qpow n p (-d) * A).cost n ≤ c := by
  have hb := A.bdd_logHouse.scalar_mul (qScalar_archBdd n p (-d))
  refine hb.good_le ((pure_scalar _).supp.mul h.supp) (h.integral.div hv)
    (b := -d + A.cost n) ?_ hc (by linarith)
  rw [add_div]
  exact (qLog_hasSt (Fits.large S) p (-d)).add h.hasSt

theorem Good.div [Fits S n] (h : A.Good n) (hv : ∀ v : FinEmb K p, A.DivAt n v d) :
    (qpow n p (-d) * A).Good n :=
  (h.div_cost hv (le_max_left 0 (A.cost n - d)) (by
    linarith [le_max_right (0 : ℝ) (A.cost n - d)])).1

end OAI.NumberTheory.ShaFiniteness.Op
