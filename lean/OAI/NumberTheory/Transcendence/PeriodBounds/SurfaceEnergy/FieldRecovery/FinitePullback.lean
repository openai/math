module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Trivialization
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Recovery
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.UnramifiedCovers
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DiskLift

/-!
# Scaling of closed cost under finite maps

The key point (*Arithmetic estimates* §C.7) is insensitivity to ramification in lifting:
one can sample downstairs while avoiding the finitely many branch values
(and any constant components). This suffices: lower bound upstairs by
the envelope using lifted holes, upper bound by lower semicontinuity and
pullback of solutions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval

universe u

namespace Course

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {ι : Type} [Finite ι] {P : ι → Port S}
  {L : Type} [Finite L] {T : L → Type}
  {p : ∀ l, T l → S} {d : ℕ}

private lemma land [∀ l, Finite (Landing (p l) P)]
    (hd : ∀ i, (∑' l, (p l ⁻¹' {(P i).center}).ncard) = d)
    (w : ι → ℝ) :
    (∑' l, ∑' j : Landing (p l) P, w j.1) = d * ∑' i, w i := by
  have step (l : L) : (∑' j : Landing (p l) P, w j.1) =
      ∑' i, ((p l ⁻¹' {(P i).center}).ncard : ℝ) * w i := by
    refine (summable_of_hasFiniteSupport (toFinite _)).tsum_sigma.trans (tsum_congr fun i => ?_)
    change (∑' _ : (p l ⁻¹' {(P i).center}), w i) = _
    rw [tsum_const, nsmul_eq_mul, Nat.card_coe_set_eq]
  simp only [step]
  rw [Summable.tsum_comm (summable_of_hasFiniteSupport (toFinite _)), ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [tsum_mul_right, ← hd i]
  let := Fintype.ofFinite L
  rw [tsum_fintype, tsum_fintype, Nat.cast_sum]

private lemma land_card [∀ l, Finite (Landing (p l) P)]
    (hd : ∀ i, (∑' l, (p l ⁻¹' {(P i).center}).ncard) = d)
    (i : ι) :
    {k : (l : L) × Landing (p l) P | k.2.1 = i}.ncard = d := by
  classical
  let R := {k : (l : L) × Landing (p l) P | k.2.1 = i}
  have t := tsum_subtype R (fun _ => (1 : ℝ))
  rw [tsum_const, Nat.card_coe_set_eq, nsmul_eq_mul, mul_one,
    Summable.tsum_sigma (summable_of_hasFiniteSupport (toFinite _))] at t
  apply Nat.cast_injective (R := ℝ)
  refine t.trans ((land hd (fun i' => if i' = i then 1 else 0)).trans ?_)
  simp

variable [∀ l, TopologicalSpace (T l)] [∀ l, ChartedSpace ℂ (T l)]

private lemma land_penalty [∀ l, Finite (Landing (p l) P)]
    (hd : ∀ i, (∑' l, (p l ⁻¹' {(P i).center}).ncard) = d)
    {Q : ∀ l, Landing (p l) P → Port (T l)}
    (b : ∀ l, Broadcast (p l) (puff P widening) (puff (Q l) widening) Sigma.fst)
    {X : Type u} [MetricSpace X] (f : S → X) :
    (∑' l, penalty (Q l) (f ∘ p l)) = d * penalty P f := by
  unfold penalty
  rw [tsum_mul_left, mul_left_comm (d:ℝ), ← land hd]
  refine congrArg (_ * ·) (tsum_congr fun l => tsum_congr fun j => ?_)
  have s : (p l) '' (puff (Q l) widening j).disk = (puff P widening j.1).disk := by
    unfold Port.disk Port.radius
    rw [← (b l).level j, ← image_comp]
    exact EqOn.image_eq fun z hz => (b l).disk j z hz
  rw [image_comp]
  exact congrArg (fun S => diam (f '' S) ^ 2) s

variable [IsSurface S] [CompactSpace S]
  [∀ l, IsSurface (T l)] [∀ l, CompactSpace (T l)]
  [Signal] [Charge.{u}] [SurfaceCosts.{u}]
  {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]

/-- One test downstairs gives bounds both ways. -/
theorem test (hp : Legal (puff P widening)) (hol : ∀ l, Hol (p l))
    (cov : ∀ l i, IsCoveringMapOn (p l) (puff P widening i).disk)
    (fin : ∀ i l, (p l ⁻¹' {(P i).center}).Finite)
    (hd : ∀ i, (∑' l, (p l ⁻¹' {(P i).center}).ncard) = d)
    (f : S → X) {u : S → X} (hu : Filled P (sample P f) u) :
    (∑' l, cost (u ∘ p l)) = d * ENNReal.ofReal (fee P (sample P f)) ∧
    d * ENNReal.ofReal (fee P (sample P f)) ≤ (∑' l, cost (f ∘ p l)) +
      d * ENNReal.ofReal (penalty P f) := by
  have hfin (l) : Finite (Landing (p l) P) := by
    have ffin (i) : Finite {x // p l x = (P i).center} := (fin i l).to_subtype
    infer_instance
  have lift (l) : ∃ Q : Landing (p l) P → Port (T l),
      Broadcast (p l) (puff P widening) (puff Q widening) Sigma.fst := by
    obtain ⟨R, b, -⟩ := Signal.lift (hol l) hp (cov l)
    let Q : Landing (p l) P → Port (T l) := R
    refine ⟨puff Q (-widening), ?_⟩
    rw [puff_puff, neg_add_cancel, puff_zero]
    exact b
  choose Q big using lift
  have b (l) : Broadcast (p l) P (Q l) Sigma.fst := by
    simpa only [puff_puff, add_neg_cancel, puff_zero] using
      Signal.puff hp (big l) (neg_nonpos.mpr widening_pos.le)
  have leg l := (b l).legal
  have read l := Signal.reads (hol l) (b l)
  let a := sample P f
  rw [show d * ENNReal.ofReal (fee P a) =
      ∑' l, ENNReal.ofReal (fee (Q l) (a ∘ Sigma.fst)) from by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun l => (Charge.for_fee (leg l) X).nonneg _)
      (summable_of_hasFiniteSupport (toFinite _)),
      (Charge.for_fee (hp.puff_base widening_pos.le) X).pull_sum leg read (land_card hd) a,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]]
  constructor
  · refine tsum_congr fun l => SurfaceCosts.temper.filled (leg l) ?_
    exact {
      continuous := hu.continuous.comp (hol l).continuous
      eq := fun j _ hx => hu.eq j.1 ((read l).disk j hx)
      weakHarmonic := hu.weakHarmonic.comp_hol (fun x _ => hol l x) (read l).ocean
    }
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← land_penalty hd big f,
      ENNReal.ofReal_tsum_of_nonneg (fun _ => penalty_nonneg ..)
        (summable_of_hasFiniteSupport (toFinite _)),
      ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun l => ?_
    rw [show a ∘ Sigma.fst = sample (Q l) (f ∘ p l) from
      funext fun j => congrArg f ((b l).disk j 0 (mem_closedBall_self
        (Q l j).radius_pos.le)).symm]
    exact sample_le (big l).legal (f ∘ p l)

variable [ExistenceOfSamples.{u}] [Stock] [Water.{u}] [Hull]

theorem scale (hol : ∀ l, Hol (p l)) (hd : ∀ᶠ x in cofinite,
    (∀ l, (p l ⁻¹' {x}).Finite) ∧ (∑' l, (p l ⁻¹' {x}).ncard) = d)
    {f : S → X} (hf : Hold f) :
    (∑' l, cost (f ∘ p l)) = (d : ℝ≥0∞) * cost f := by
  let := reference S
  let hull l := Hull.cover_compact (hol l)
  let E := {x | ((∀ l, (p l ⁻¹' {x}).Finite) ∧ (∑' l, (p l ⁻¹' {x}).ncard) = d) ∧
                 ∀ l, x ∉ branchValues (p l)}
  have ev : E ∈ cofinite := hd.and (eventually_all.mpr fun l =>
    mem_cofinite.mpr (show (branchValues (p l))ᶜᶜ |>.Finite from by
      rw [compl_compl]; exact (hull l).1))
  obtain ⟨A, ha, freq⟩ := (Crew.bot S).frequent (tame S) (mem_cofinite.mp ev)
  let sol (w : Drop S A) := (Water.supply w.legal X).solve (sample w.P f)
  let sampled (w : Drop S A) := d * ENNReal.ofReal (fee w.P (sample w.P f))
  let tot := ∑' l, cost (f ∘ p l)
  let high (w : Drop S A) := tot + d * ENNReal.ofReal (penalty w.P f)
  let pull (w : Drop S A) (l : L) : C(T l, X) :=
    ⟨_, (sol w).continuous.comp (hol l).continuous⟩
  let due (g : ∀ l : L, C(T l, X)) := ∑' l, cost (g l)
  have bounds : ∃ᶠ w in drip S A, due (pull w) = sampled w ∧ sampled w ≤ high w := by
    refine freq.mono ?_
    rintro w ⟨-, -, good⟩
    have sub i : (puff w.P widening i).disk ⊆ E := fun x hx =>
      by_contra fun h => disjoint_left.mp (good i) h hx
    have center i : (w.P i).center ∈ E := sub i (puff w.P widening i).center_mem_disk
    exact test w.n.legal hol
      (fun l i => (hull l).2.mono fun x hx => (sub i hx).2 l)
      (fun i => (center i).1.1) (fun i => (center i).1.2) f (sol w)
  have lim : Tendsto sampled (drip S A) (𝓝 (d * cost f)) :=
    ENNReal.Tendsto.const_mul (drip_tendsto (tame S) hf A) (.inr (by finiteness))
  refine le_antisymm ?_ (le_of_tendsto_of_tendsto_of_frequently lim ?_
    (bounds.mono fun _ => And.right))
  · let g (l : L) : C(T l, X) := ⟨_, hf.continuous.comp (hol l).continuous⟩
    have conv : Tendsto pull (drip S A) (𝓝 g) := by
      refine tendsto_pi_nhds.mpr fun l =>
        ContinuousMap.tendsto_iff_tendstoUniformly.mpr (Metric.tendstoUniformly_iff.mpr fun ε e => ?_)
      filter_upwards [drip_uniform (tame S).tape hf.continuous ha e] with w h x
      rw [dist_comm]
      exact h (sol w) (p l x)
    have ls : LowerSemicontinuous due :=
      lowerSemicontinuous_tsum fun l => ExistenceOfSamples.lsc.comp (continuous_apply l)
    refine le_of_forall_lt_imp_le_of_dense fun r hr => ge_of_tendsto_of_frequently lim ?_
    exact (bounds.and_eventually (conv.eventually (ls g r hr))).mono fun _ h =>
      h.2.le.trans h.1.1.le
  · have tiny : Tendsto (fun w => penalty w.P f) (drip S A) (𝓝 0) := by
      obtain ⟨C, _, pos, hold⟩ := (tame S).hold_iff.mp hf
      refine tendsto_order.mpr ⟨fun _ neg => Eventually.of_forall fun _ =>
        neg.trans_le (penalty_nonneg ..), fun ε e => ?_⟩
      exact (dripping.eventually (penalty_tiny (tame S).tape ha C pos e)).mono fun w h => h w.n hold
    simpa only [ENNReal.ofReal_zero, mul_zero, add_zero] using
      (ENNReal.Tendsto.const_mul (a := (d : ℝ≥0∞)) (ENNReal.tendsto_ofReal tiny)
        (.inr (by finiteness))).const_add tot

end Course

theorem Course.of_prerequisites [Signal] [Hull] [Stock]
    [Water.{u}] [Charge.{u}] [SurfaceCosts.{u}] [ExistenceOfSamples.{u}] :
    Course.{u} where
  many hp _ hd _ hf := Course.scale hp hd hf
  pull hp d hd _ hf := by
    simpa only [tsum_fintype, Fintype.sum_unique] using (Course.scale (d := d) (fun _ : Unit => hp)
      (hd.mono fun x h => ⟨fun _ => h.1, by rw [tsum_fintype, Fintype.sum_unique]; exact h.2⟩) hf)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
