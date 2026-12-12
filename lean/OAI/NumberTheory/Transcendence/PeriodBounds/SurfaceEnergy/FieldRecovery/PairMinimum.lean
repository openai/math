module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Trivialization
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SymmetricFields

/-!
# Paired comparison

For *Arithmetic estimates* §C.9. Pass the paired inequality to surface costs; deduce
a minimality estimate by midpoint iteration. Express the RHS still in
terms of (scalar) surface costs; assume finiteness throughout.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

universe u

section
variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]

structure Priced (f : S → X) : Prop where
  hold : Hold f
  finite : cost f ≠ ⊤

lemma due_cost_ofReal {f : S → X} (hf : Priced f) : ENNReal.ofReal (due f) = cost f :=
  ENNReal.ofReal_toReal hf.finite

end

lemma Priced.tendsto {S : Type} [MetricSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    [ExistenceOfSamples.{u}] [Charge.{u}]
    {f : S → X} (hf : Priced f) (ht : Tame S) (A : ℝ) :
    Tendsto (fun d => fee d.P (sample d.P f)) (drip S A) (𝓝 (due f)) :=
  ((ENNReal.tendsto_toReal hf.finite).comp (drip_tendsto ht hf.hold A)).congr'
    (Eventually.of_forall fun d => ENNReal.toReal_ofReal
      ((Charge.for_fee d.legal X).nonneg _))

attribute [local instance] Fresh.pure

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]

variable [Stock] [Fresh] [ExistenceOfSamples.{u}] [ExistenceOfSamples.{0}] [Charge.{u}] [Charge.{0}] [FluxComparison.{u}]
    {f g : S → X}

theorem coupled (hf : Priced f) (hg : Priced g) {t : S → I}
    (ha : Priced (meet f g t)) (hb : Priced (meet g f t))
    (hd : Priced (gap f g)) (hs : Priced (signed f g t)) :
    due (meet f g t) + due (meet g f t) - due f - due g ≤
      (due (signed f g t) - due (gap f g)) / 2 := by
  let := reference S
  have ht := tame S
  obtain ⟨A, _, n⟩ := drips ht.tape
  exact le_of_tendsto_of_tendsto'
    ((((ha.tendsto ht A).add (hb.tendsto ht A)).sub (hf.tendsto ht A)).sub (hg.tendsto ht A))
    (((hs.tendsto ht A).sub (hd.tendsto ht A)).div_const 2)
    fun d => (FluxComparison.rules d.legal X).paired (sample d.P f) (sample d.P g) (sample d.P t)

omit [Stock] [ExistenceOfSamples.{u}] [ExistenceOfSamples.{0}] [Charge.{u}] [Charge.{0}] [FluxComparison.{u}] in
lemma due_scale [Spring.{0,0}] (r : ℝ) (a : S → ℝ) :
    due (fun z => r * a z) = r ^ 2 * due a := by
  have e := cost_similarity a (r * ·) |r| (abs_nonneg _) (fun x y => by
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]) ⟨by fun_prop, fun u v h => by
      rw [real_wCenter, real_wCenter, ← integral_const_mul]
      simp_rw [h]⟩
  rw [sq_abs] at e
  change cost (fun z => r * a z) = _ at e
  rw [due, e, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), due]

theorem minimum [Rest.{u}] [Spring.{0,0}]
    (hm : ∀ t : I, Priced (meet f g (fun _ => t)))
    (hd : ∀ t : I, Priced (gap f (meet f g (fun _ => t))))
    (hr : Revision f g) :
    due (gap f g) ≤ due g - due f := by
  let F (t : I) := meet f g (fun _ => t)
  have hm (t : I) : Priced (F t) := hm t
  have e0 : F 0 = f := funext fun _ => chord_zero ..
  have hf : Priced f := e0 ▸ hm 0
  have lower (t : I) : due f ≤ due (F t) := by
    refine ENNReal.toReal_mono (hm t).finite (Rest.nondecrease hf.hold (hm t).hold ?_)
    obtain ⟨U, K, hu, hk, s, w, out⟩ := hr
    exact ⟨U, K, hu, hk, s, w, fun x hx => by simp [F, meet, out hx]⟩
  have d (t : I) : Priced (gap f (F t)) := hd t
  have v (t : I) : due (gap f (F t)) = (t : ℝ)^2 * due (gap f g) := by
    rw [show gap f (F t) = fun z => (t : ℝ) * gap f g z by
      funext z; unfold gap F meet; rw [dist_comm, dist_chord_left], due_scale]
  have stronger (n : ℕ) (t : I) :
      (1 - (1/2:ℝ)^n) * (t : ℝ)^2 * due (gap f g) ≤ due (F t) - due f := by
    induction n generalizing t with
    | zero => simpa using lower t
    | succ n ih =>
      let m := fun _ : S => halfTime
      have p : meet f (F t) m = F (t * halfTime) := funext fun _ => chord_chord_tip ..
      have q : meet (F t) f m = F (t * halfTime) := by
        rw [← p]
        exact funext fun _ => chord_halfTime_symm ..
      have z : signed f (F t) m = gap f (F 0) := by
        rw [e0]
        funext x
        simp [signed, gap, m]
      have h := coupled (t := m) hf (hm t) (by rw [p]; exact hm _)
        (by rw [q]; exact hm _) (d _) (by rw [z]; exact d _)
      rw [p,q,z,v,v] at h
      specialize ih (t * halfTime)
      rw [show ((t * halfTime : I) : ℝ) = _ * (1/2) from rfl] at ih
      rw [show ((0:I) : ℝ) = 0 from rfl] at h
      rw [pow_succ]
      linear_combination h + 2 * ih
  have e : F 1 = g := funext fun _ => chord_one ..
  simpa [e] using le_of_tendsto'
    (((tendsto_pow_atTop_nhds_zero_of_lt_one
      (show 0 ≤ (1:ℝ)/2 by norm_num) (by norm_num)).const_sub 1).mul_const
        (((1:I):ℝ)^2) |>.mul_const _) (fun n => stronger n 1)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
