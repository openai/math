module

public import OAI.NumberTheory.Transcendence.Deep.Fontaine.BC
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Scalar
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Norm
public import Mathlib.NumberTheory.Real.Irrational

/-! # Interface to annulus algebra

For tertiary P1 thm:J-lift, including the argument by modification and bundle splitting
to obtain potential semistability from de Rhamness.

We package intermediate theory here for parallel proof development and resource use.
`Model p` summarizes analytic/algebraic ingredients, including their interaction with the
Fontaine period rings. `Models` (assembly target) will be proved by constructing the rings
and checking each property, using Witt vectors and an annulus with irrational endpoints.
End results do not require any identification of `A` with a pre-existing object.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.FF

open Arith.Local Deep


variable (p : ℕ) [Fact p.Prime]

/-- One common choice of roots for Tate periods. -/
def eps : Cyclo p (integers ℂ_[p]) := FontaineBase.root p _

/-- Interface to annulus algebra at one prime. -/
structure Model where
  /- endpoints -/
  A : Type
  L : Type
  [ringA : NormedCommRing A]
  [oneA : NormOneClass A]
  [algA : NormedAlgebra ℚ_[p] A]
  [ultraA : IsUltrametricDist A]
  [completeA : CompleteSpace A]
  [domA : IsDomain A]
  [pidA : IsPrincipalIdealRing A]
  [fieldL : NontriviallyNormedField L]
  [algL : NormedAlgebra ℚ_[p] L]
  [ultraL : IsUltrametricDist L]
  [completeL : CompleteSpace L]
  lo : A →ₐ[ℚ_[p]] L
  /-- High endpoint, using one Frobenius. -/
  hi : A →ₐ[ℚ_[p]] L
  lo_injective : Function.Injective lo
  hi_injective : Function.Injective hi
  norm_A (x : A) : ‖x‖ = max ‖lo x‖ ‖hi x‖
  continuous_lo : Continuous lo
  continuous_hi : Continuous hi
  pivot : L → ℤ
  pivot_zero : pivot 0 = 0
  pivot_one : pivot 1 = 0
  pivot_mul {x y} : x ≠ 0 → y ≠ 0 → pivot (x*y) = pivot x + pivot y
  pivot_p : pivot p = 1
  pivot_lo_le_hi (x : A) : pivot (lo x) ≤ pivot (hi x)
  unit_iff {x : A} : x ≠ 0 → (IsUnit x ↔ pivot (lo x) = pivot (hi x))

  /- Galois -/
  [actA : MulSemiringAction (GQp p) A]
  [actL : MulSemiringAction (GQp p) L]
  [towerA : SMulCommClass (GQp p) ℚ_[p] A]
  [towerL : SMulCommClass (GQp p) ℚ_[p] L]
  [contA : ContinuousSMul (GQp p) A]
  [contL : ContinuousSMul (GQp p) L]
  [isoA : IsIsometricSMul (GQp p) A]
  [isoL : IsIsometricSMul (GQp p) L]
  lo_act (g : GQp p) (x) : lo (g • x) = g • lo x
  hi_act (g : GQp p) (x) : hi (g • x) = g • hi x

  /- evaluation and t -/
  eval : A →ₐ[ℚ_[p]] BDPlus p
  eval_injective : Function.Injective eval
  eval_act (g : GQp p) (x) : eval (g • x) = BDPlus.act g (eval x)
  proj_continuous (n : ℕ) : Continuous (fun x => BPos.proj n (eval x))
  surjective_res : Function.Surjective (fun x => BDPlus.θ p (eval x))
  t : A
  eval_t : eval t = BPos.t (eps p)
  hi_t : hi t = p * lo t
  dvd_iff_res (x) : t ∣ x ↔ BDPlus.θ p (eval x) = 0

  /- scalars -/
  scalar : unram p →ₐ[ℚ_[p]] A
  eval_scalar (x) : eval (scalar x) = algebraMap (unram p) _ x
  norm_scalar (x) : ‖scalar x‖ = ‖x‖
  hi_scalar {g : GQp p} (hg : IsGeoFrob g p) (x) :
    hi (scalar x) = lo (scalar (g⁻¹ • x))

  /- cyclic annulus patches -/
  constant {h : ℕ} [NeZero h] (x : ZMod h → A)
    (hx : ∀ i, hi (x i) = lo (x (i+1))) (i) : ∃ c, x i = scalar c
  descend {h : ℕ} [NeZero h] (d : ZMod h → ℤ) (x : ZMod h → A)
    (hx : ∀ i, hi (x i) = (p : L) ^ d i * lo (x (i+1))) :
    ∃ y : ZMod h → BC p, (∀ i, (y i : BD p) = BD.inc p (eval (x i))) ∧
      ∀ i, BC.φ (y i) = ((p : ℚ_[p]) ^ d i) • y (i+1)
  solve_unit {h : ℕ} [NeZero h] (b : ZMod h → L)
    (hb : ∀ i, b i ≠ 0) (hs : ∑ i, pivot (b i) = 0) :
    ∃ x : ZMod h → A, (∀ i, IsUnit (x i)) ∧ ∀ i, hi (x i) = b i * lo (x (i+1))
  solve_add {h : ℕ} [NeZero h] (b : ZMod h → L)
    (hb : ∀ i, b i ≠ 0) (hs : 0 ≤ ∑ i, pivot (b i)) (c : ZMod h → L) :
    ∃ x : ZMod h → A, ∀ i, hi (x i) - b i * lo (x (i+1)) = c i

  /- analytic ingredients -/
  F : Type
  [fieldF : NontriviallyNormedField F]
  [charF : CharP F p]
  [ultraF : IsUltrametricDist F]
  [completeF : CompleteSpace F]
  [closedF : IsAlgClosed F]
  norm_rat {a : F} : a ≠ 0 → ∃ q : ℚ, ‖a‖ = (p : ℝ) ^ (q : ℝ)
  exists_norm (q : ℚ) : ∃ a : F, ‖a‖ = (p : ℝ) ^ (q : ℝ)
  r : ℝ
  r_pos : 0 < r
  r_irr : Irrational r
  teich : F →*₀ A
  norm_teich (a) : ‖lo (teich a)‖ = ‖a‖ ^ r
  hi_teich (a) : hi (teich a) = lo (teich (a^p))
  norm_pivot {x : L} :
    x ≠ 0 → ∃ q : ℚ, ‖x‖ = (p : ℝ) ^ (-(pivot x : ℝ) + q*r)
  approx (x : L) : x ∈ (AddSubgroup.closure
    {y | ‖y‖ ≤ ‖x‖ ∧ ∃ (k : ℤ) (a : F), y = (p : L) ^ k * lo (teich a)}).topologicalClosure
  carry (a b : F) : lo (teich a) + lo (teich b) - lo (teich (a+b)) ∈ (AddSubgroup.closure
    {y | ∃ (k : ℤ) (c : F), 1 ≤ k ∧ ‖c‖ ≤ max ‖a‖ ‖b‖ ∧
      y = (p : L) ^ k * lo (teich c)}).topologicalClosure

/-- Existence of the package, assembled. -/
def Models : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Nonempty (Model p)

namespace Model

attribute [instance] ringA oneA algA ultraA completeA domA pidA
attribute [instance] fieldL algL ultraL completeL
attribute [instance] actA actL towerA towerL contA contL isoA isoL
attribute [instance] fieldF charF ultraF completeF closedF

variable {p} (M : Model p)

instance : CharZero M.A where
  cast_injective x y h := by
    exact_mod_cast (show (x : ℚ_[p]) = y from
      (algebraMap ℚ_[p] M.A).injective (by rwa [map_natCast,map_natCast]))
instance : CharZero M.L where
  cast_injective x y h := by
    exact_mod_cast (show (x : ℚ_[p]) = y from
      (algebraMap ℚ_[p] M.L).injective (by rwa [map_natCast,map_natCast]))

def toBD : M.A →ₐ[ℚ_[p]] BD p :=
  ((BD.inc p).restrictScalars ℚ_[p]).comp M.eval

def θ : M.A →ₐ[ℚ_[p]] ℂ_[p] :=
  ((BDPlus.θ p).restrictScalars ℚ_[p]).comp M.eval

lemma toBD_eq (x) : M.toBD x = BD.inc p (M.eval x) := rfl

lemma θ_eq (x) : M.θ x = BDPlus.θ p (M.eval x) := rfl

lemma toBD_injective : Function.Injective M.toBD :=
  (BD.inj p).comp M.eval_injective

lemma toBD_act (g : GQp p) (x) : M.toBD (g • x) = BD.act g (M.toBD x) := by
  rw [toBD_eq, toBD_eq, eval_act, BD.act_inc]

lemma θ_act (g : GQp p) (x) : M.θ (g • x) = g • M.θ x := by
  rw [θ_eq, θ_eq, eval_act, BDPlus.θ_act]

lemma surjective_θ : Function.Surjective M.θ := M.surjective_res

lemma continuous_θ : Continuous M.θ := by
  have h : 0 < ((1 : ℕ) : ℕ∞) := by simp
  exact ((BT.continuous_θ h).comp (M.proj_continuous 1)).congr fun x => BT.θ_proj h _

lemma dvd_iff (x) : M.t ∣ x ↔ M.θ x = 0 := M.dvd_iff_res x

lemma θ_t : M.θ M.t = 0 := (M.dvd_iff _).mp dvd_rfl

lemma toBD_t : M.toBD M.t = BD.t (eps p) := by rw [toBD_eq, eval_t, BD.inc_t]

lemma t_ne : M.t ≠ 0 := by
  intro h
  exact BD.t_ne _ (M.toBD_t.symm.trans (by rw [h,map_zero]))

lemma pivot_hi_t : M.pivot (M.hi M.t) = 1 + M.pivot (M.lo M.t) := by
  rw [hi_t, pivot_mul, pivot_p]
  · exact_mod_cast (Fact.out : p.Prime).ne_zero
  · exact (map_ne_zero_iff _ M.lo_injective).mpr M.t_ne

lemma act_t (g : GQp p) :
    g • M.t = (((cyc p g : ℤ_[p]) : ℚ_[p])) • M.t := by
  apply M.toBD_injective
  rw [toBD_act, map_smul, toBD_t, BD.act_t_qp, Algebra.smul_def]

lemma toBD_scalar (x) : M.toBD (M.scalar x) = algebraMap (unram p) _ x := by
  rw [toBD_eq, eval_scalar]
  exact (BD.inc p).commutes x.val

lemma θ_scalar (x) : M.θ (M.scalar x) = algebraMap (unram p) _ x := by
  rw [θ_eq, eval_scalar]
  exact (BDPlus.θ p).commutes x.val

lemma scalar_act (g : GQp p) (x) : M.scalar (g • x) = g • M.scalar x := by
  apply M.eval_injective
  rw [eval_scalar, eval_act, eval_scalar]
  exact (BDPlus.act_alg g x.val).symm

lemma scalar_isometry : Isometry M.scalar :=
  Isometry.of_dist_eq fun x y => by rw [dist_eq_norm, ← map_sub, norm_scalar, dist_eq_norm]

lemma pivot_inv (x) : M.pivot x⁻¹ = -M.pivot x := by
  by_cases hx : x = 0
  · simp [hx, pivot_zero]
  rw [eq_neg_iff_add_eq_zero, ← M.pivot_mul (inv_ne_zero hx) hx, inv_mul_cancel₀ hx, pivot_one]

lemma pivot_div {x y} (hx : x ≠ 0) (hy : y ≠ 0) :
    M.pivot (x/y) = M.pivot x - M.pivot y := by
  rw [div_eq_mul_inv, M.pivot_mul hx (inv_ne_zero hy), pivot_inv, sub_eq_add_neg]

lemma pivot_pow (x) (n : ℕ) : M.pivot (x^n) = n * M.pivot x := by
  induction n with
  | zero => simp [pivot_one]
  | succ n ih =>
    by_cases hx : x = 0
    · simp [hx,pivot_zero]
    rw [pow_succ, M.pivot_mul (pow_ne_zero _ hx) hx, ih, Nat.cast_succ, add_mul, one_mul]

lemma pivot_zpow (x) (n : ℤ) : M.pivot (x^n) = n * M.pivot x := by
  cases n with
  | ofNat n => simp [pivot_pow]
  | negSucc n => rw [zpow_negSucc, pivot_inv, pivot_pow, ← neg_mul]; rfl

lemma pivot_p_zpow (n : ℤ) : M.pivot ((p : M.L)^n) = n := by
  rw [pivot_zpow, pivot_p, mul_one]

end Model
end OAI.NumberTheory.Transcendence.FF
