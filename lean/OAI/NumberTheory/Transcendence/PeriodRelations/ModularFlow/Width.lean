module

public import OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow.Bases
public import OAI.NumberTheory.Transcendence.PeriodRelations.TensorCost.GaussianWidth
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Widths and directional integrals
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow

open Tensor Tensor.Flat TensorCost
open scoped Classical RealInnerProductSpace

open MeasureTheory Filter Cap
open scoped Real

instance : IsFiniteMeasure turn := by unfold turn; infer_instance

lemma turn_int {f : ℝ → ℝ} (h : Continuous f) : Integrable f turn :=
  h.integrableOn_Ioc

@[simp] lemma turn_real : turn.real Set.univ = 2 * π := by
  simp [turn, measureReal_def, Real.pi_pos.le]

@[fun_prop] lemma dir_cont : Continuous dir := by
  unfold dir
  fun_prop

lemma norm_dir (t : ℝ) : ‖dir t‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, dir, Real.cos_sq_add_sin_sq]

lemma phase (x : Plane) : ∃ θ, ∀ t, ⟪x, dir t⟫ = ‖x‖ * Real.sin (t + θ) := by
  let z : ℂ := ⟨x 1, x 0⟩
  have norm : ‖x‖ = ‖z‖ := by
    rw [EuclideanSpace.norm_eq, Complex.norm_def, Complex.normSq_apply]
    simp [Fin.sum_univ_two, z, ← sq, add_comm]
  refine ⟨z.arg, fun t => ?_⟩
  rw [norm, Real.sin_add]
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Real.inner_apply]
  change z.im * Real.cos t + z.re * Real.sin t = _
  linear_combination -Real.sin t * Complex.norm_mul_cos_arg z -
    Real.cos t * Complex.norm_mul_sin_arg z

lemma generic_vec {x : Plane} (hx : x ≠ 0) : ∀ᵐ t ∂turn, ⟪x, dir t⟫ ≠ 0 := by
  apply ae_restrict_of_ae
  apply (Set.Countable.measure_zero _ volume)
  obtain ⟨θ, e⟩ := phase x
  apply (Set.countable_range (fun n : ℤ => n * π - θ)).mono
  intro t ht
  have : Real.sin (t + θ) = 0 := by simpa [e, hx] using ht
  obtain ⟨n, h⟩ := Real.sin_eq_zero_iff.mp this
  exact ⟨n, sub_eq_iff_eq_add.mpr h⟩

lemma generic (S : Finset Plane) :
    ∀ᵐ t ∂turn, Set.InjOn (fun x => ⟪x, dir t⟫) (S : Set Plane) := by
  suffices ∀ᵐ t ∂turn, ∀ x y : S, ⟪x.val, dir t⟫ = ⟪y.val, dir t⟫ → x.val = y.val by
    exact this.mono fun t h _ hx _ hy => h ⟨_, hx⟩ ⟨_, hy⟩
  refine ae_all_iff.mpr fun x => ae_all_iff.mpr fun y => ?_
  by_cases e : x.val = y.val
  · simp [e]
  simpa [e, inner_sub_left, sub_eq_zero] using generic_vec (sub_ne_zero.mpr e)

lemma translate {f : ℝ → ℝ} (h : Function.Periodic f (2*π)) (s : ℝ) :
    ∫ t, f (t+s) ∂turn = ∫ t, f t ∂turn := by
  simp only [turn, ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rw [intervalIntegral.integral_comp_add_right]
  simpa [add_comm] using h.intervalIntegral_add_eq s 0

lemma antipode (f : Plane → ℝ) :
    ∫ t, f (-dir t) ∂turn = ∫ t, f (dir t) ∂turn := by
  have h (t) : -dir t = dir (t+π) := by ext i; fin_cases i <;> simp [dir]
  simp_rw [h]
  exact translate (f := fun t => f (dir t)) (fun t => by simp [dir]) _

lemma linear_avg (x : Plane) : ∫ t, ⟪x, dir t⟫ ∂turn = 0 := by
  have := antipode (fun g => ⟪x, g⟫)
  simp only [inner_neg_right, integral_neg] at this
  linarith

lemma pos_avg (x : Plane) : ∫ t, max ⟪x, dir t⟫ 0 ∂turn = ‖x‖ * 2 := by
  let f := fun t => max (Real.sin t) 0
  obtain ⟨θ, e⟩ := phase x
  have e' (t) : max ⟪x, dir t⟫ 0 = ‖x‖ * f (t+θ) := by
    simp [e, f, mul_max_of_nonneg _ _ (norm_nonneg _)]
  simp_rw [e']
  rw [integral_const_mul, translate (fun t => by simp [f])]
  refine congrArg _ ?_
  have c : Continuous f := by unfold f; fun_prop
  rw [turn, ← intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ← intervalIntegral.integral_add_adjacent_intervals
      (c.intervalIntegrable 0 π) (c.intervalIntegrable π _)]
  have a : Set.EqOn f Real.sin (Set.uIcc 0 π) := by
    rw [Set.uIcc_of_le Real.pi_pos.le]
    exact fun _ h => max_eq_left (Real.sin_nonneg_of_nonneg_of_le_pi h.1 h.2)
  have b : Set.EqOn f (fun _ => 0) (Set.uIcc π (2*π)) := by
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]
    rintro t ⟨lo, hi⟩
    apply max_eq_right
    rw [← sub_add_cancel t π, Real.sin_add_pi]
    exact neg_nonpos.mpr (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
  rw [intervalIntegral.integral_congr a, intervalIntegral.integral_congr b, integral_sin]
  norm_num

lemma support_cont (S : Finset Plane) : Continuous (support S) := by
  unfold support
  split <;> fun_prop

lemma support_int (S : Finset Plane) : Integrable (fun t => support S (dir t)) turn :=
  turn_int ((support_cont _).comp dir_cont)

lemma width_integral (S : Finset Plane) : width S = (∫ t, support S (dir t) ∂turn) / 2 := by
  let := (Sweep.finite S).fintype
  have e := integral_congr_ae (μ := turn) (.of_forall fun t => Sweep.sweep S (dir t))
  have hi : Integrable (fun t => support S (-dir t)) turn :=
    turn_int ((support_cont _).comp dir_cont.neg)
  rw [integral_add (support_int S) hi,
    antipode, integral_finsetSum _ (fun _ _ => turn_int (by fun_prop))] at e
  simp only [pos_avg, ← Finset.sum_mul] at e
  rw [← Sweep.formula]
  change (∑ᶠ e : Sweep.sides S, dist e.val.1 e.val.2) / _ = _
  simp only [finsum_eq_sum_of_fintype, dist_eq_norm_sub']
  linarith

lemma inner_bound (x : Plane) (t : ℝ) : |⟪x, dir t⟫| ≤ ‖x‖ := by
  simpa [norm_dir] using abs_real_inner_le_norm x (dir t)

lemma width_bound {S : Finset Plane} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ S, ‖x‖ ≤ r) : width S ≤ π * r := by
  rw [width_integral]
  have e := integral_mono (support_int S) (integrable_const r) (fun t => by
    unfold support
    split
    · exact Finset.sup'_le _ _ fun x hx => ((le_abs_self _).trans (inner_bound x t)).trans (h _ hx)
    exact hr)
  rw [integral_const, turn_real, smul_eq_mul] at e
  linarith

lemma Block.pivot_measurable (B : Block) (i) : MeasurableSet {t | B.pivot (dir t) i} := by
  have m : Measurable (fun t j => B.earlier (dir t) j i) := by
    unfold earlier
    fun_prop
  exact measurableSet_setOfPred.mpr ((measurable_of_countable
    (f := fun p : Fin B.m → Prop => B.col i ∉ Submodule.span ℚ (B.col '' {j| p j}))).comp m)

namespace Tile
variable (T : Tile)

lemma pivot_measurable (i) : MeasurableSet {t | T.pivot (dir t) i} :=
  (T.block i.1).pivot_measurable i.2

lemma weight_int : Integrable (fun t => T.weight (dir t)) turn := by
  unfold weight
  apply integrable_finsetSum
  intro i _
  exact (turn_int (by fun_prop)).indicator (T.pivot_measurable i)

/-! ## Poles

Use chambers indexed by positive wall subsets realized by vectors, including
degenerate chambers. The pole is the corresponding point on a zonotope:
signed sum. The label is an actual vector with the given comparison pattern.
-/

def wall : T.Port × T.Port ⊕ Fin 2 → Plane := Sum.elim
  (fun ij => T.site ij.1 - T.site ij.2)
  (fun i => EuclideanSpace.single i T.radius)

def chamber (g : Plane) : Set (T.Port × T.Port ⊕ Fin 2) :=
  {i | 0 < ⟪T.wall i, g⟫}

abbrev Pole := Set.range T.chamber

def label (v : T.Pole) : Plane := v.prop.choose

def pole (v : T.Pole) : Plane :=
  ∑ i, if i ∈ v.val then T.wall i else -T.wall i

def best (g : Plane) : T.Pole := ⟨T.chamber g, g, rfl⟩

def poles : Finset Plane := Finset.univ.image T.pole

def h (t : ℝ) := support T.poles (dir t)

lemma h_cont : Continuous T.h := by
  have m (S : Finset Plane) : Continuous (fun t => support S (dir t)) :=
    (support_cont _).comp dir_cont
  exact m T.poles
lemma h_int : Integrable T.h turn := turn_int T.h_cont

lemma mem_poles (v) : T.pole v ∈ T.poles := Finset.mem_image_of_mem _ (Finset.mem_univ _)

lemma poles_nonempty : T.poles.Nonempty := ⟨_, T.mem_poles (T.best 0)⟩

lemma pole_le (v) (t) : ⟪T.pole v, dir t⟫ ≤ T.h t :=
  le_support (T.mem_poles v) _

lemma sum_le_h (t) : (∑ i, |⟪T.wall i, dir t⟫|) ≤ T.h t := by
  apply le_trans _ (T.pole_le (T.best (dir t)) t)
  rw [pole, sum_inner]
  apply Finset.sum_le_sum
  intro i _
  simp only [best, chamber, Set.mem_ofPred]
  split
  next h => exact (abs_of_pos h).le
  next h => rw [inner_neg_left, abs_of_nonpos (le_of_not_gt h)]

lemma h_lower (t) : T.radius ≤ T.h t := by
  apply le_trans _ (T.sum_le_h t)
  rw [Fintype.sum_sum_type]
  apply le_add_of_nonneg_of_le (by positivity)
  simp [wall, Fin.sum_univ_two, dir, PiLp.inner_apply]
  rw [abs_of_nonneg T.radius_nn, ← add_mul, mul_comm]
  apply le_mul_of_one_le_right T.radius_nn
  nlinarith [sq_abs (Real.cos t), sq_abs (Real.sin t), Real.cos_sq_add_sin_sq t,
    abs_nonneg (Real.cos t), abs_nonneg (Real.sin t)]

lemma label_best (g : Plane) (i : T.Port) :
    T.pivot (T.label (T.best g)) i ↔ T.pivot g i := by
  let z := T.label (T.best g)
  have e (j k) :
      ⟪T.site k, z⟫ < ⟪T.site j, z⟫ ↔ ⟪T.site k, g⟫ < ⟪T.site j, g⟫ := by
    have hp : T.chamber z = T.chamber g := (T.best g).prop.choose_spec
    simpa [chamber, wall, inner_sub_left] using Set.ext_iff.mp hp (.inl (j, k))
  have hp (j) : (T.block i.1).earlier (T.label (T.best g)) j i.2 ↔
      (T.block i.1).earlier g j i.2 := by
    have a := e ⟨_, j⟩ i
    have b := e i ⟨_, j⟩
    simp only [site, z] at a b
    unfold Block.earlier
    simp only [le_antisymm_iff, ← not_lt, a, b]
  simp only [pivot, Block.pivot, hp]

lemma unique_max : ∀ᵐ t ∂turn, ∀ v,
    T.h t ≤ ⟪T.pole v, dir t⟫ → v = T.best (dir t) := by
  have m : ∀ᵐ t ∂turn, ∀ i, T.wall i ≠ 0 → ⟪T.wall i, dir t⟫ ≠ 0 :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun _ => generic_vec (by assumption)
  refine m.mono fun t ht v e => ?_
  have bound i : ⟪if i ∈ v.val then T.wall i else -T.wall i, dir t⟫ ≤
      |⟪T.wall i, dir t⟫| := by
    split
    · exact le_abs_self _
    · rw [inner_neg_left]; exact neg_le_abs _
  rw [pole, sum_inner] at e
  have each := (Finset.sum_eq_sum_iff_of_le (fun i _ => bound i)).mp
    (le_antisymm (Finset.sum_le_sum fun i _ => bound i) ((T.sum_le_h t).trans e))
  apply Subtype.ext
  ext i
  change i ∈ v.val ↔ 0 < ⟪T.wall i, dir t⟫
  specialize each i (Finset.mem_univ _)
  split at each
  next h =>
    refine iff_of_true h (lt_of_le_of_ne (by rw [each]; exact abs_nonneg _) (Ne.symm (ht i ?_)))
    have h' : 0 < ⟪T.wall i, T.label v⟫ := show i ∈ T.chamber (T.label v) from
      (v.prop.choose_spec.symm ▸ h)
    intro he
    simp [he] at h'
  next h =>
    rw [inner_neg_left] at each
    exact iff_of_false h (by linarith [abs_nonneg ⟪T.wall i, dir t⟫])

/-! ## Distant width estimate -/

variable (H : ℕ)

def bad : Set ℝ := {t | ∃ v i,
    T.pivot (dir t) i ∧ ¬ T.pivot (T.label v) i ∧
    H * (T.h t - ⟪T.pole v, dir t⟫) < T.h t + T.radius}

def residual : ℝ → ℝ := (T.bad H).indicator (fun t => T.h t + T.radius)

lemma residual_int : Integrable (T.residual H) turn := by
  apply (turn_int (T.h_cont.add continuous_const)).indicator
  unfold bad
  simp_rw [Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro v
  apply MeasurableSet.iUnion
  intro i
  simp_rw [Set.ofPred_and]
  apply (T.pivot_measurable i).inter
  apply MeasurableSet.inter (MeasurableSet.const _)
  apply measurableSet_lt <;> have := T.h_cont <;> fun_prop

lemma base_nn (t) : 0 ≤ T.h t + T.radius :=
  add_nonneg (T.radius_nn.trans (T.h_lower _)) T.radius_nn

lemma residual_nn (t) : 0 ≤ T.residual H t :=
  Set.indicator_nonneg (fun _ _ => T.base_nn _) _

def err := (∫ t, T.residual H t ∂turn) / 2

lemma err_nn : 0 ≤ T.err H := div_nonneg (integral_nonneg (T.residual_nn _)) (by norm_num)

lemma err_limit : Tendsto T.err atTop (nhds 0) := by
  have lim : ∀ᵐ t ∂turn, Tendsto (fun n => T.residual n t) atTop (nhds 0) := by
    refine T.unique_max.mono fun t hu => ?_
    have e : ∀ᶠ n in atTop, ∀ v, v ≠ T.best (dir t) →
        T.h t + T.radius ≤ (n:ℕ) * (T.h t - ⟪T.pole v, dir t⟫) := by
      refine eventually_all.mpr fun v => eventually_all.mpr fun hv => ?_
      have g := sub_pos.mpr (lt_of_not_ge fun h => hv (hu v h))
      filter_upwards [eventually_ge_atTop ⌈(T.h t + T.radius) / _⌉₊] with n hn
      exact (div_le_iff₀ g).mp (Nat.ceil_le.mp hn)
    apply tendsto_const_nhds.congr'
    refine e.mono fun n hn => Eq.symm (Set.indicator_of_notMem ?_ _)
    rintro ⟨v, i, p, np, lt⟩
    exact lt.not_ge (hn _ (by rintro rfl; exact np ((T.label_best _ _).mpr p)))
  have bound n : ∀ᵐ t ∂turn, ‖T.residual n t‖ ≤ T.h t + T.radius :=
    .of_forall fun t => by
      rw [Real.norm_of_nonneg (T.residual_nn ..)]
      unfold residual Set.indicator
      split
      · exact le_rfl
      exact T.base_nn _
  unfold err
  simpa using (tendsto_integral_of_dominated_convergence (f := fun _ => 0) _
    (fun n => (T.residual_int n).aestronglyMeasurable) (T.h_int.add (integrable_const _))
    bound lim).div_const 2

/-- Pole set at scale. -/
def ringAt (k : ℝ) := Finset.univ.image (fun v => k • T.pole v)

lemma ring_nonempty (k) : (T.ringAt k).Nonempty :=
  Finset.univ_nonempty.image _

lemma ring_support {k : ℝ} (hk : 0 ≤ k) (t) :
    support (T.ringAt k) (dir t) = k * T.h t := by
  apply le_antisymm
  · rw [support, dite_eq_left (T.ring_nonempty k)]
    apply Finset.sup'_le
    intro x hx
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
    rw [real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (T.pole_le v t) hk
  obtain ⟨x, hx, e⟩ := Sweep.xmax T.poles_nonempty (dir t)
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hx
  rw [h, ←e, Sweep.X_eq, ← real_inner_smul_left]
  apply le_support; exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩

lemma ring_width {k : ℝ} (hk : 0 ≤ k) :
    width (T.ringAt k) = k * width T.poles := by
  simp only [width_integral, ring_support T hk, integral_const_mul, h, mul_div_assoc]

variable (R : ℕ)

def src (v : T.Pole) := ((R:ℝ) * H) • T.pole v

def core := T.ringAt ((R:ℝ)*H)

/-- Sites for the symbol-extension. On pivots no extension needed. -/
def echo (f : T.Face R) (v) :=
  if T.pivot (T.label v) f.1 then T.src H R v
  else ((R:ℝ)*(H+1)) • T.pole v - T.face R f

def more (f : T.Face R) := T.core H R ∪ Finset.univ.image (T.echo H R f)

def surcharge := ∑ f : T.Face R,
  bits (T.D f.1) * (width (T.more H R f) - width (T.core H R))

lemma mem_core (v) : T.src H R v ∈ T.core H R :=
  Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩

lemma more_nonempty (f) : (T.more H R f).Nonempty :=
  (T.ring_nonempty _).mono Finset.subset_union_left

lemma more_support (f) (t) :
    support (T.more H R f) (dir t) - support (T.core H R) (dir t) ≤
    (if T.pivot (dir t) f.1 then 0 else R * T.h t - ⟪T.face R f, dir t⟫) +
      R * T.residual H t := by
  have fx := abs_le.mp ((inner_bound (T.face R f) t).trans (T.face_bound R f))
  have rp : (0:ℝ) ≤ R := Nat.cast_nonneg _
  have hp : (0:ℝ) ≤ H := Nat.cast_nonneg _
  have tail : 0 ≤ R * T.residual H t := mul_nonneg rp (T.residual_nn ..)
  obtain ⟨x, hx, e⟩ := Sweep.xmax (T.more_nonempty H R f) (dir t)
  rw [←e, Sweep.X_eq]

  by_cases hr : x ∈ T.core H R
  · apply (sub_nonpos.mpr (le_support hr _)).trans
    refine add_nonneg ?_ tail
    split
    · exact le_rfl
    exact sub_nonneg.mpr (fx.2.trans (mul_le_mul_of_nonneg_left (T.h_lower t) rp))
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp ((Finset.mem_union.mp hx).resolve_left hr)
  have np : ¬ T.pivot (T.label v) f.1 := by
    intro h
    rw [echo, ite_eq_left h] at hr
    exact hr (T.mem_core H R v)
  rw [echo, ite_eq_right np, inner_sub_left, real_inner_smul_left,
    core, ring_support T (mul_nonneg rp hp)]
  have hv := mul_le_mul_of_nonneg_left (T.pole_le v t)
    (mul_nonneg rp (add_nonneg hp zero_le_one))
  split
  next p =>
    rcases lt_or_ge (H * (T.h t - ⟪T.pole v, dir t⟫)) (T.h t + T.radius) with lt|ge
    · rw [residual, Set.indicator_of_mem (show t ∈ T.bad H from ⟨v, _, p, np, lt⟩)]
      linarith only [hv, fx.1]
    · linarith only [tail, fx.1,
        mul_le_mul_of_nonneg_left ge rp,
        mul_le_mul_of_nonneg_left (T.pole_le v t) rp]
  linarith only [hv, tail]

def charge (f : T.Face R) (t : ℝ) :=
  bits (T.D f.1) * (support (T.more H R f) (dir t) - support (T.core H R) (dir t))

lemma charge_int (f) : Integrable (T.charge H R f) turn := by
  unfold charge
  exact Integrable.const_mul ((support_int _).sub (support_int _)) _

lemma charge_sum :
    (∫ t, ∑ f, T.charge H R f t ∂turn) / 2 = T.surcharge H R := by
  rw [integral_finsetSum _ (fun _ _ => T.charge_int ..), Finset.sum_div, surcharge]
  apply Finset.sum_congr rfl
  intro f _
  simp only [charge, integral_const_mul, integral_sub (support_int _) (support_int _),
    mul_div_assoc, sub_div, width_integral]

lemma charge_bound (t) :
    ∑ f, T.charge H R f t ≤
    (bits (T.Sol R) * R) * T.h t -
    (∑ f : T.Face R, (if T.pivot (dir t) f.1 then 0 else bits (T.D f.1)) *
      ⟪T.face R f, dir t⟫) +
    (bits (T.Rim R) * R) * T.residual H t := by
  rw [T.sol_bits R (dir t), bits_pi]
  simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro f _
  refine (mul_le_mul_of_nonneg_left (T.more_support H R f t) (bits_nonneg (T.D f.1))).trans ?_
  split <;> exact le_of_eq (by ring)

lemma surcharge_bound :
    T.surcharge H R ≤
    bits (T.Sol R) * R * width T.poles - T.vol R * T.w +
    bits (T.Rim R) * R * T.err H := by
  obtain ⟨e, he⟩ := T.flux R
  have p (t) := T.charge_bound H R t
  simp_rw [he] at p
  have i₀ := T.h_int.const_mul (bits (T.Sol R) * R)
  have i₁ := T.weight_int.const_mul (T.vol R)
  have i₂ : Integrable (fun t => ⟪e, dir t⟫) turn := turn_int (by fun_prop)
  have i₃ := (T.residual_int H).const_mul (bits (T.Rim R) * R)
  have le := integral_mono (integrable_finsetSum _ fun _ _ => T.charge_int ..)
    ((i₀.sub (i₁.add i₂)).add i₃) p
  rw [integral_add' (i₀.sub (i₁.add i₂)) i₃, integral_sub' i₀ (i₁.add i₂), integral_add' i₁ i₂,
    linear_avg, add_zero, integral_const_mul, integral_const_mul, integral_const_mul] at le
  rw [← charge_sum, width_integral, w, err]
  exact (div_le_div_of_nonneg_right le zero_le_two).trans
    (by simp [add_div, sub_div, mul_div_assoc, h])

lemma rim_bits : bits (T.Rim R) = T.skin R * bits T.X := by
  rw [bits_pi, bits_pi]
  exact T.sum_face' R (fun i => bits (T.D i))

def target (v : T.Pole) := ((R:ℝ)*(H+1)/2) • T.pole v

def shell := T.ringAt ((R:ℝ)*(H+1)/2)

/-- Choose a shell number. Width budget uniformly in grid size. -/
lemma width_budget {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℕ, ∀ R : ℕ, 1 ≤ R →
      bits (T.Sol R) * width (T.core H R) + T.surcharge H R ≤
      2 * bits (T.Sol R) * width (T.shell H R) - T.vol R * (T.w - ε) := by
  have lim := T.err_limit.const_mul (T.skinConst * bits T.X)
  rw [mul_zero] at lim
  obtain ⟨H, he⟩ := (lim.eventually (gt_mem_nhds hε)).exists
  change T.skinConst * bits T.X * T.err H < ε at he
  refine ⟨H, fun R hR => ?_⟩
  have step : bits (T.Rim R) * R * T.err H ≤ T.vol R * ε := by
    rw [rim_bits]
    apply le_trans _ (mul_le_mul_of_nonneg_left he.le (T.vol_nn R))
    linarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (T.skin_bound R hR) (bits_nonneg T.X))
      (T.err_nn H)]
  rw [core, shell, ring_width T (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
    ring_width T (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (Nat.cast_nonneg _) zero_le_one)) zero_le_two)]
  linarith only [step, T.surcharge_bound H R]

/-- Midpoint endpoint radius constant. -/
def span := T.radius + (H+1) * ∑ v, ‖T.pole v‖ + 1

lemma span_gt : T.radius < T.span H := by
  unfold span
  exact (le_add_of_nonneg_right (by positivity)).trans_lt (lt_add_one _)

lemma span_pos : 0 < T.span H := T.radius_nn.trans_lt (T.span_gt H)

lemma face_le (f) : ‖T.face R f‖ ≤ R * T.span H :=
  (T.face_bound ..).trans (mul_le_mul_of_nonneg_left (T.span_gt H).le (Nat.cast_nonneg _))

lemma echo_le (f v) : ‖T.echo H R f v‖ ≤ R * T.span H := by
  have rp := Nat.cast_nonneg (α := ℝ) R
  have hp := Nat.cast_nonneg (α := ℝ) H
  have single := Finset.single_le_sum (f := fun w => ‖T.pole w‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ v)
  have m := mul_le_mul_of_nonneg_left single (mul_nonneg rp (add_nonneg hp zero_le_one))
  unfold echo span
  split
  · rw [src, norm_smul, Real.norm_of_nonneg (mul_nonneg rp hp)]
    linarith only [m, rp, mul_nonneg rp (norm_nonneg (T.pole v)), mul_nonneg rp T.radius_nn]
  · apply (norm_sub_le ..).trans
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg rp (add_nonneg hp zero_le_one))]
    linarith only [m, rp, T.face_bound R f]

end Tile
end OAI.NumberTheory.Transcendence.PeriodRelations.ModularFlow
