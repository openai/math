module

public import OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.Margin
public import OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries.SmallMean
public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.MeanEstimate

/-!
# Paying deficits

Coefficient-cost deficit has small mean. Use `recover` paying
the dimension charge; cap all places by a summable majorant from
the budget. See also `VolumeComparison.Volume.Mass` for similar estimates for a
single place, `PeriodBounds.SectorLimits.ArchimedeanBound`, and the prior works (besides the
papers, particularly IteratedPeriods p-adic Schanuel).
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice
open Tensor PeriodBounds ExactCosts Puiseux Arith MatrixApprox
open Filter Topology

variable {J K F : Type} [Fintype J] [Field K] [NumberField K] [Field F] {e : J → ℕ+}
variable {M : PortLayout} {X : Type} [Fintype X] [Nonempty X]
variable {i : K →+* F} {d : Level} {S : J → ℝ} {s : GrowthBudget K e} {C : ℝ}
variable (T : TensorSeries M X i d S s C)

open MeasureTheory
open scoped EmbeddingLaw BigOperators
attribute [local instance] primes_fact

theorem locker_payout {X F : Type} [Fintype X] [Nonempty X] [Field F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] {V : Set RPlace}
    {B : ConicProfile F} {t : ℝ} (D : Sheet B V t)
    {v : RPlace} (hv : v ∈ V)
    {L : Layout Plane X} {x : X → F} {debt credit : ℝ}
    (cost : (w : RPlace) → (F →+* completedAt w) → ℝ)
    {bill : RPlace → ℝ} (paid : HasSum bill credit)
    (charge : ∀ w, Fund (sky F w) (cost w) (bill w))
    (norm : ∀ w (σ : F →+* completedAt w),
      t * Real.log (size w (σ ∘ x)) ≤ cost w σ)
    (floor : B.log L x - debt ≤
      D.mean v hv L x + t * ∑' w, if w = v then 0 else tailFee w x) :
    let μ := D.joint v hv
    let g (z : (F →+* completedAt v) × Warm v t) :=
      B.log L x - z.2.log L (z.1 ∘ x) + cost v z.1
    Integrable g μ ∧ (∫ z, g z ∂μ) ≤ debt + credit := by
  have chain : t * (∑' w, if w = v then 0 else tailFee w x) + bill v ≤ credit := by
    refine hasSum_le (fun w => ?_)
      (((summable_tailFee_else x v).hasSum.mul_left t).add (hasSum_ite_eq v (bill v))) paid
    by_cases e : w = v
    · subst w; simp
    simp only [e,ite_false,add_zero]
    rw [tailFee, ← integral_const_mul]
    exact (integral_mono ((integrable_event _ (fun y => Real.log (size w y))
      measurable_id).const_mul t) (charge w).integrable (norm w)).trans (charge w).mean
  have lc := (charge v).comp (D.joint_fst v hv)
  have m := integrable_log (μ := D.joint v hv) L x measurable_fst measurable_snd
  have c := integrable_const (μ := D.joint v hv) (B.log L x)
  refine ⟨(c.sub m).add lc.integrable,?_⟩
  refine (integral_add (c.sub m) lc.integrable).le.trans ?_
  rw [integral_sub' c m, integral_const, probReal_univ, one_smul, ← Sheet.mean]
  linear_combination chain + floor + lc.mean

variable [CharZero F] [Algebra.IsAlgebraic ℚ F]
variable {V : Set RPlace} {r : Roof F V}
variable {B : ConicProfile F} {t : ℝ} {D : Sheet B V t} {v : RPlace}
variable {A h : ℝ}

def localTax (_ : TensorSeries M X i d S s C) (v : RPlace) :=
  𝔼 σ, s.eta d.lam C S v σ

theorem tax_local (v) : Fund (sky F v) (T.tax v) (T.localTax v) := by
  have p : Fund (sky K v) (s.eta d.lam C S v) (T.localTax v) :=
    ⟨Eventually.of_forall fun _ => s.eta_nonneg d.lam_pos.le T.pos.le T.shallow,
      Integrable.of_finite, (integral_sky ..).le⟩
  exact p.comp (sky_pull v i)

theorem tax_fund (D : Sheet B V t) (hv : v ∈ V) :
    Fund (D.joint v hv) (fun z => T.tax v z.1) T.delta :=
  ((T.tax_local v).comp (D.joint_fst v hv)).raise
    (s.eta_le_delta d.lam_pos.le T.pos.le T.shallow)

def locker (_ : TensorSeries M X i d S s C) (A t : ℝ) (l : ℕ) (v : RPlace) (x : ℝ) :=
  t * (infinity v / 2) * breadth (Fin l → X) + l * (5*C*A*x)

theorem locker_fund (ha : 0 < A) (ht : 0 < t) (l : ℕ) (v) :
    Fund (sky F v) (fun σ => T.locker A t l v (T.tax v σ))
      (T.locker A t l v (T.localTax v)) :=
  (Fund.const (mul_nonneg
    (mul_nonneg ht.le (div_nonneg (infinity_nonneg v) (by norm_num))) (breadth_nonneg _))).add
    (((T.tax_local v).scale (by have := T.pos; positivity)).scale (by positivity))

omit [CharZero F] [Algebra.IsAlgebraic ℚ F] in
theorem locker_sum (l : ℕ) :
    HasSum (fun v => T.locker A t l v (T.localTax v))
      (t/2 * breadth (Fin l → X) + l * (5*C*A*T.delta)) := by
  have hi : HasSum infinity 1 := hasSum_ite_eq none 1
  rw [show t/2 = t * (1/2) by ring]
  exact (((hi.div_const _).mul_left _).mul_right _).add
    (((s.eta_summable ..).hasSum.mul_left _).mul_left _)

variable {l : ℕ} {a : J → ℤ}

omit [CharZero F] [Algebra.IsAlgebraic ℚ F] in
theorem cap_locker (ha : 0 < A) (ht : t = A*d.lam) (p : T.Pearl B A h l a)
    (v) (σ : F →+* completedAt v) :
    t * T.cap l a v σ ≤ T.locker A t l v (T.tax v σ) := by
  rw [locker, mul_comm (l : ℝ), ht]
  exact T.cap_tax ha p v σ

theorem tail_locker (ha : 0 < A) (ht : t = A*d.lam) (p : T.Pearl B A h l a)
    (v : RPlace) :
    t * tailFee v (vec (T.crest l a)) ≤ T.locker A t l v (T.localTax v) := by
  have hp : 0 < t := ht.symm ▸ mul_pos ha d.lam_pos
  have Fd := T.locker_fund ha hp l v
  rw [tailFee, ← integral_const_mul]
  exact (integral_mono ((integrable_event _ (fun y => Real.log (size v y))
    measurable_id).const_mul t) Fd.integrable (fun σ =>
    (mul_le_mul_of_nonneg_left (T.log_size_le_cap p.ne v σ) hp.le).trans
      (T.cap_locker ha ht p v σ))).trans Fd.mean

def toll (B : ConicProfile F) (A h : ℝ) (l : ℕ) (a : J → ℤ) (z : Slip F v t) :=
  B.log (scene M X l h) (vec (T.crest l a))
    - z.2.log (scene M X l h) (z.1 ∘ vec (T.crest l a))
    + T.locker A t l v (T.tax v z.1)

theorem toll_fund (bridge : D.Bridge) (ha : 0 < A) (ht : t = A*d.lam)
    (p : T.Pearl B A h l a) (hv : v ∈ V) :
    Fund (D.joint v hv) (T.toll B A h l a) (16*T.spend A*l) := by
  have hp : 0 < t := ht.symm ▸ mul_pos ha d.lam_pos
  have floor := T.recover bridge ha ht p hv
  rw [← sub_sub_eq_add_sub] at floor
  have paid := locker_payout D hv (fun v σ => T.locker A t l v (T.tax v σ)) (T.locker_sum l)
    (T.locker_fund ha hp l)
    (fun v σ => (mul_le_mul_of_nonneg_left (T.log_size_le_cap p.ne v σ) hp.le).trans
      (T.cap_locker ha ht p v σ)) floor
  refine ⟨?_,paid.1,paid.2.trans ?_⟩
  · filter_upwards [D.ae_perks v hv] with z hz
    rw [Pi.zero_apply, toll]
    linear_combination T.cap_upper B p.ne hp.le hz h + T.cap_locker ha ht p v z.1
  rw [T.spend_eq]
  have nn := mul_nonneg (mul_nonneg T.pos.le ha.le) T.delta_nonneg
  linear_combination 11*(l:ℝ)*nn

end OAI.NumberTheory.Transcendence.VolumeComparison.TensorSeries
