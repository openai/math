module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Core
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Close
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Ambient
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Center

/-!
# Length on localized states
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

open MeasureTheory

section
variable [UniformLengthLaw]
variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]

lemma uniform_length (a : Bond) (S : ℝ) :
    TendstoUniformlyOn (fun n x => (radial n).len t (x.rho n)) length atTop
      {x : StateSpace A t ι | x.Close a S} := by
  obtain ⟨b,g⟩ := length_rate (ι := ι) a a
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  filter_upwards [b.ready_eventually S, b.tendsto_fee.eventually_lt_const he] with n hn h x hx
  rw [dist_comm]
  exact (g hx hn le_rfl (radial_mono (by omega))).1.trans_lt h

lemma tendsto_length_of_approx {x : StateSpace A t ι} (h : x.Localized)
    {f : AmbientSpace.Series A ι} (b : Bond) (d : ∀ᶠ n in atTop,
      dist x.val (AmbientSpace.embed t (f n)) ≤ b.fee n) :
    Tendsto (fun n => (radial n).len t (f n)) atTop (𝓝 x.length) := by
  obtain ⟨a,h⟩ := h
  obtain ⟨c,g⟩ := length_rate (ι := ι) a b
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [c.ready_eventually 1, c.tendsto_fee.eventually_lt_const he, d] with n hn p dn
  exact ((g h hn le_rfl (radial_mono (by omega))).2 _ dn).trans_lt p

lemma integral_length {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {u : Ω → StateSpace A t ι} {a : Bond} {S : ℝ}
    (h : ∀ᵐ z ∂μ, (u z).Close a S)
    (i : ∀ n, Integrable (fun z => A.length ((u z).rho n)) μ) :
    Integrable (fun z => (u z).length) μ ∧
    Tendsto (fun n => ∫ z, (radial n).len t ((u z).rho n) ∂μ) atTop
      (𝓝 (∫ z, (u z).length ∂μ)) := by
  let f n z := (radial n).len t ((u z).rho n)
  have hf n : Integrable (f n) μ := (i n).sub (integrable_const _)
  have g n := (hf n).aestronglyMeasurable
  have v := uniform_length (A := A) (t := t) (ι := ι) a S
  have lim := h.mono fun z hz => v.tendsto_at hz
  have ev := Metric.tendstoUniformlyOn_iff.mp v 1 zero_lt_one
  obtain ⟨m,hm⟩ := ev.exists
  have hl : Integrable (fun z => (u z).length) μ :=
    ((integrable_const (1 : ℝ)).add (hf m).norm).mono'
      (aestronglyMeasurable_of_tendsto_ae atTop g lim)
      (h.mono fun z hz => by
        simpa only [dist_zero_right] using!
          (dist_triangle _ (f m z) 0).trans (add_le_add_left (hm _ hz).le _))
  refine ⟨hl, tendsto_integral_filter_of_dominated_convergence _
    (.of_forall g) ?_ ((integrable_const (1 : ℝ)).add hl.norm) lim⟩
  exact ev.mono fun n hn => h.mono fun z hz => by
    simpa only [dist_zero_right] using!
      (dist_triangle (f n z) (u z).length 0).trans
        (add_le_add_left ((dist_comm ..).trans_le (hn _ hz).le) _)

namespace SumLength

lemma tendsto_length {x : StateSpace A t ι} (h : x.Localized) :
    Tendsto (fun n => (radial n).len t (x.rho n)) atTop (𝓝 x.length) := by
  obtain ⟨a,h⟩ := h
  exact (uniform_length a 1).tendsto_at h

section
variable [CoreLaw]

lemma continuousOn_length (a : Bond) (S : ℝ) :
    ContinuousOn length {x : StateSpace A t ι | x.Close a S} := by
  exact (uniform_length a S).continuousOn ((Eventually.of_forall fun n =>
    ((A.continuous_length.comp (lipschitz_restrict (radial n)).continuous).sub
      continuous_const).continuousOn).frequently)
end

variable [CloseLaw] [AmbientSpace.AmbientFacts]

lemma length_chord {x y : StateSpace A t ι} (hx : x.Localized) (hy : y.Localized) (s : I) :
    (chord x y s).length = (1 - s : ℝ) * x.length + s * y.length := by
  obtain ⟨a,c,d⟩ := (hx.eventually.and hy.eventually).exists
  let f n := chord (x.rho n) (y.rho n) s
  have h := geoconvex_close a 1 c d s
  refine tendsto_nhds_unique
    (tendsto_length_of_approx (f := f) (Close.localized h) (a + a) ?_)
    ((((tendsto_length hx).const_mul _).add ((tendsto_length hy).const_mul _)).congr
      (fun n => by
        simp only [DigitBand.len, f]
        rw [A.length_chord (x.rho n) (y.rho n) s]
        ring))
  filter_upwards [a.ready_eventually 1] with n hn
  rw [isometry_val.map_chord]
  dsimp only [f]
  rw [(AmbientSpace.isometry_embed _).map_chord]
  refine (dist_chord_le ..).trans ?_
  refine (add_le_add
    (mul_le_mul_of_nonneg_left (close_dist c hn le_rfl) (sub_nonneg.mpr s.prop.2))
    (mul_le_mul_of_nonneg_left (close_dist d hn le_rfl) s.prop.1)).trans ?_
  linarith only [Bond.fee_add a a n]

variable [CoreLaw]

open scoped OAI.NumberTheory.Transcendence.Schanuel OAI.Analysis.Harmonic

lemma length_wCenter (u : C(Circle, StateSpace A t ι)) {a : Bond} {S : ℝ} (h : ∀ z, (u z).Close a S) :
    (wCenter u).length = ∫ z, (u z).length ∂OAI.Analysis.Harmonic.circleMeasure := by
  let f (n) : C(Circle, A (box ι n)) :=
    ⟨_, (lipschitz_restrict (radial n)).continuous.comp u.continuous⟩
  have i n : Integrable (fun z => A.length ((f n) z)) OAI.Analysis.Harmonic.circleMeasure :=
    loop_integrable (A.continuous_length.comp (f n).continuous)
  have g : (wCenter u).Localized :=
    Close.localized (wClosed_close a S u h)
  refine tendsto_nhds_unique
    (tendsto_length_of_approx (f := fun n => wCenter (f n)) g (a+a) ?_)
    ((integral_length (μ := OAI.Analysis.Harmonic.circleMeasure) (.of_forall h) i).2.congr fun n => ?_)
  · filter_upwards [a.ready_eventually S] with n hn
    let p : C(Circle, AmbientSpace A t ι) := ⟨_, isometry_val.continuous.comp u.continuous⟩
    let q : C(Circle, AmbientSpace A t ι) :=
      ⟨_, (AmbientSpace.isometry_embed _).continuous.comp (f n).continuous⟩
    rw [wMap_val.map u p (fun _ => rfl), (AmbientSpace.wMap_embed _).map _ q (fun _ => rfl)]
    refine (lipschitz_wCenter.dist_le_mul ..).trans ?_
    rw [NNReal.coe_one, one_mul]
    refine (ContinuousMap.dist_le (Bond.fee_nonneg ..)).mpr fun z =>
      (close_dist (h z) hn le_rfl).trans ?_
    rw [two_mul]
    exact Bond.fee_add ..
  · change (∫ z, (radial n).len t ((f n) z) ∂OAI.Analysis.Harmonic.circleMeasure) = _
    simp only [DigitBand.len]
    rw [Arena.length_wCenter, integral_sub (i n) (integrable_const _)]
    simp

open Metric InnerProductSpace
open OAI.Analysis.Harmonic (poisson)

lemma harmonic_length {f : ℂ → StateSpace A t ι} (hf : WHolo f (Metric.closedBall 0 1))
      {a : Bond} {S : ℝ} (h : ∀ z : Circle, (f z).Close a S) :
    (∀ z ∈ Metric.closedBall (0:ℂ) 1, (f z).Close a S) ∧
    InnerProductSpace.HarmonicContOnCl (fun z => (f z).length) (Metric.ball 0 1) := by
  let u : C(Circle, _) := ⟨_, hf.continuousOn.comp_continuous continuous_subtype_val
    (fun z => sphere_subset_closedBall z.property)⟩
  have e := hf.eq_fill u (fun _ => rfl)
  have k (z : ℂ) (hz : z ∈ closedBall 0 1) : (f z).Close a S := by
    rcases lt_or_eq_of_le (mem_closedBall.mp hz) with lt | eq
    · rw [e hz, fill_eq lt]
      exact wClosed_close a S _ (fun _ => h _)
    · exact h ⟨z,eq⟩
  refine ⟨k, ?_⟩
  let v (z : ℂ) := (f z).length
  have c : ContinuousOn v (sphere 0 1) :=
    ((continuousOn_length a S).comp hf.continuousOn k).mono sphere_subset_closedBall
  have p : poisson v 0 1 = v := by
    funext z
    by_cases hz : z ∈ ball 0 1
    · rw [OAI.Analysis.Harmonic.poisson_eq_move_avg hz c, OAI.Analysis.Harmonic.avg_eq_integral_one]
      unfold v
      rw [e (ball_subset_closedBall hz), fill_eq hz,
        length_wCenter (a := a) (S := S) _ (fun _ => h _)]
      rfl
    · exact ite_eq_right hz
  exact show HarmonicContOnCl v _ from p ▸ OAI.Analysis.Harmonic.poisson.harmonicContOnCl c

end SumLength
end

theorem LengthLaw.of_prerequisites [UniformLengthLaw] [CoreLaw] [CloseLaw]
    [AmbientSpace.AmbientFacts] : LengthLaw where
  tendsto_length := SumLength.tendsto_length
  continuousOn_length := SumLength.continuousOn_length
  length_chord := SumLength.length_chord
  length_wCenter := SumLength.length_wCenter
  harmonic_length := SumLength.harmonic_length

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
