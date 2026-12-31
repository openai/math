module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Tail
public import OAI.ArithmeticGeometry.Langlands.ZpMatRep
public import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Period
import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Estimate

/-!
# Periods on the tube

We specialize the period argument to matrix readings and the tube family,
and switch the denominator from t to μ. We get a shadow of the reading on
the tube in the tail ring; it takes the desired value at crossings and is
close to a rational multiple of a fixed power of μ.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

open ArithmeticGeometry.Langlands

open FF Filter

variable {p : ℕ} [Fact p.Prime]

variable [Theory]

local notation "m" => FF.mu p (Cp p) tail

/-- A reading realized in tail periods. -/
structure Shadow (w c : ℕ) (A : inertia p → ℤ_[p]) where
  val : Tube p → Tail p
  good : (tube p c).core.Good val
  cross {h} (hh : 1 < h) (hc : c ≤ h) (g) :
    val (Tube.cross hh g) = (A g : ℚ_[p]) • m ^ w
  error : ∃ C ≥ (0 : ℝ), ∀ y, c ≤ y.h → ∃ a : ℚ_[p],
    ‖val y - a • m ^ w‖ ≤ C * radius p y.h

namespace Frame

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Theory] in
private lemma readings (L : Matrix ι ι ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p]) :
    ∃ a : ι → ι → ℚ_[p], ∀ x, (L x : ℚ_[p]) = ∑ i, ∑ j, (x i j : ℚ_[p]) * a i j := by
  let a (i j : ι) := L (Matrix.single i j 1)
  refine ⟨fun i j => a i j, fun x => ?_⟩
  have e : x = ∑ i, ∑ j, x i j • Matrix.single i j 1 := by
    simpa [Matrix.smul_single] using Matrix.matrix_eq_sum_single x
  have h : L x = ∑ i, ∑ j, x i j * a i j := by
    simpa only [map_sum, map_smul, smul_eq_mul] using congrArg L e
  simp [h]

local notation "t₀" => t p (Cp p) Region.allPlus

variable [Theta] [TLaws] [ScalarTheory] {w : ℕ}

private lemma periods_linear (M : ZpMatRep p (Gp p) ι) (b : Frame M.qp w)
    (hw : w ≠ 0) :
    ∃ r > (0 : ℝ),
      ∀ {Y : Type} [Nonempty Y] {S : Family p Y} [S.Full] [Perfectoid p S.R]
        (u : S.Path), (∀ y, (u.g y).width ≤ r) →
      ∀ (L : Matrix ι ι ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p]),
      ∃ f, u.IsPeriod w f ∧ ∀ y σ, u.g y = Twist.gal σ →
        f y = (L (M σ) : ℚ_[p]) • t₀ ^ w := by
  obtain ⟨r, hr, h⟩ := periods M.qp b hw
  refine ⟨r, hr, ?_⟩
  intro Y _ S _ _ u hu L
  obtain ⟨F, hF, cross⟩ := h u hu
  obtain ⟨a, ha⟩ := readings L
  refine ⟨fun y => ∑ i, ∑ j, F y i j * algebraMap _ _ (a i j), ?_, ?_⟩
  · exact Family.Path.IsPeriod.sum _ _ fun i _ =>
      Family.Path.IsPeriod.sum _ _ fun j _ => (hF i j).mul_scalar _
  · intro y σ hy
    dsimp only
    rw [cross y σ hy, ha]
    simp only [Finset.sum_smul, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      ZpMatRep.qp_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, map_mul]
    ring

local notation "R" => B.res p (Tilt p (Cp p)) (Region.le_allPlus tail)

variable [Divisors]

omit [ScalarTheory] in
private lemma adjust :
    ∃ d : Tail p, m^w = R (t₀ ^ w) * d := by
  have hm : Associated m (t p (Cp p) tail) :=
    associated_mu_t (fun _ hs => (inv_lt_one_of_one_lt₀ (FF.one_lt_p p)).trans_le hs)
  rw [map_pow, res_t]
  exact hm.pow_pow.symm.dvd

omit [Theta] [TLaws] [ScalarTheory] [Divisors] in
private lemma res_norm (x : Plus p) : ‖R x‖ = ‖circle x‖ := by
  rw [B.norm_plusTail, B.gauss_res (show (1:ℝ) ∈ tail from le_refl (1:ℝ)), B.norm_unit,
    circle, B.gauss_res (Region.mem_unit.mpr rfl)]

omit [ScalarTheory] in
lemma mu_nonzero : m ≠ 0 := by
  have hm : Associated m (t p (Cp p) tail) :=
    associated_mu_t (fun _ hs => (inv_lt_one_of_one_lt₀ (FF.one_lt_p p)).trans_le hs)
  exact ne_zero_of_dvd_ne_zero t_ne_zero hm.dvd

theorem shadows [LocalInput p] (M : ZpMatRep p (Gp p) ι) (b : Frame M.qp w)
    (hw : w ≠ 0) :
    ∃ c ≥ 4, ∀ L : Matrix ι ι ℤ_[p] →ₗ[ℤ_[p]] ℤ_[p],
      Nonempty (Shadow w c (fun g => L (M g))) := by
  obtain ⟨r, hr, h⟩ := periods_linear M b hw
  obtain ⟨c, hc, hr, he⟩ := ((eventually_ge_atTop 4).and ((radius_small p 1 hr).and
    (radius_small p 1 (pExpRadius_pos p)))).exists
  rw [one_mul] at hr he
  let u : (tube p c).core.Path :=
    ⟨fun y => (deepen c y).twist, flatGood_tube.core⟩
  have hu (y) : (u.g y).width ≤ radius p c :=
    (Tube.width _).trans ((radius_strictAnti p).antitone (deepen_deep c y))
  refine ⟨c, hc, fun L => ?_⟩
  obtain ⟨f, hf, hf'⟩ := h u (fun y => (hu y).trans hr.le) L
  obtain ⟨d, hd⟩ := adjust (p := p) (w := w)
  refine ⟨⟨(fun y => R (f y) * d), (hf.good.res _).mul (Family.good_const d), ?_, ?_⟩⟩
  · intro n hn hcn g
    have e : u.g (Tube.cross hn g) = Twist.gal g := by
      dsimp only [u]
      rw [deepen_eq _ hcn, Tube.twist_cross]
    rw [hf' _ _ e, hd, map_smul, smul_mul_assoc]
  · obtain ⟨C, hC, hest⟩ := Estimate.apply hf
    refine ⟨C * ‖d‖, by positivity, fun y hy => ?_⟩
    obtain ⟨a, ha⟩ := hest y ((hu y).trans_lt he)
    have hwy : (u.g y).width ≤ radius p y.h := by
      dsimp only [u]
      rw [deepen_eq _ hy]
      exact y.width
    refine ⟨a, ?_⟩
    rw [hd, ← smul_mul_assoc, ← sub_mul, ← map_smul, ← map_sub, norm_mul, res_norm,
      map_sub, map_smul, circle, map_pow, res_t, mul_right_comm C]
    exact mul_le_mul_of_nonneg_right
      (ha.trans (mul_le_mul_of_nonneg_left hwy hC)) (norm_nonneg _)

end Frame
end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
