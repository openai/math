module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatWalkDistance
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatDiscreteTimeError
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatContinuousRepresentative

/-!
# Lighting the stove
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

universe u

@[expose] def fuel (v a T : ℝ) :=
  max (spatialBound v a T) (max √(temporalBoundSq v a T) (max 1 (bell v a T)))

lemma walkBound_pos (v a T) : 0 < fuel v a T :=
  lt_max_of_lt_right (lt_max_of_lt_right (lt_max_of_lt_left zero_lt_one))

variable
  [Keel] [QuotientMetricLaws] [Harbor] [Window.{u}] [Comparison.{u}]
  [Variational.{u}] [Relaxation.{u}]

section
variable
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
  [IsSurface S] [BorelSpace S]
  {k : Kind} {p : k.Plane → S} {g : ConformalMetric S}
  {X : Type u} [MetricSpace X] [WSpace X] [Space X]
  [CompleteSpace X] [DiskSpace X] [PureSpace X]
  {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} (hr : Ready g B ρ)
  {f} (hf : Admissible g ρ f)

include hr hf

lemma Ready.ignite :
    Wreath g B ρ f (flow f) ∧ Lit f := by
  obtain ⟨F,h⟩ := wreath hr hf
  obtain ⟨d,hd⟩ := hf.span
  obtain ⟨v,hv⟩ := stride
  obtain ⟨m⟩ := Face.exists_face k
  obtain ⟨l,w⟩ := lit_of_tendsto (hf.continuous hr.buoy.cont) F h.zero fun t ht x =>
    walk_limit (schedule ht).1 (schedule ht).2 x
      (A := bell v d.m (4*(t+1)) * d.bound g (p x) ^ 2) fun _ hr' n hn =>
      (by
        simpa only [h.zero,Function.comp_apply] using
          (h.ribbon hr hf h.zero m).error hr.valid h.cont
            (h.stands m hr ((Relaxation.facts hr).test hf)) hv (hr.buoy.vine d)
            (h.zero ▸ hr.buoy.veil hd) hr' ⟨ht, by linarith⟩ n hn x)
  refine ⟨⟨h.substitute hr.buoy.coast (fun t ht => ?_),l.zero, fun t ht => w t ht ▸ h.cont t ht⟩,l⟩
  rw [w t ht]
  exact ⟨h.square ht,d₂_self ..⟩

lemma Ready.track {v} (hv : Stride v) {d : Depth S} (hd : d.Span g p f) (T) :
    Track f (d.bound g ∘ p) T (fuel v d.m T) ∧
      ∀ t ∈ Icc 0 T, ∀ x, g.BondDomination p (flow f t) x (fuel v d.m T * d.bound g (p x)) := by
  obtain ⟨m⟩ := Face.exists_face k
  have h := (hr.ignite hf).1
  have b := h.ribbon hr hf h.zero m
  have w := hr.buoy.vine d
  have vf : SupportedAction (d.bound g ∘ p) 1 (flow f 0) := by rw [h.zero]; exact hr.buoy.veil hd
  have spatial {t} (ht : t ∈ Icc 0 T) :
      Reach (d.bound g ∘ p) (fuel v d.m T) (flow f t) := by
    intro x y hxy
    have := w.pos x
    refine (b.reach hv w vf ht (h.cont t ht.1) x y hxy).trans ?_
    gcongr; exact le_max_left ..
  refine ⟨⟨fun _ ht => spatial ht,?_,?_⟩, fun _ ht x =>
    hr.buoy.pitch.mp ((spatial ht).veil w x)⟩
  · intro t s ht hs x
    have := w.pos x
    refine (b.tempo hv w vf h.cont hs ht x).trans ?_
    gcongr
    exact le_max_of_le_right (le_max_left ..)
  · intro t r ht hr' n hn x
    have l := b.error hr.valid h.cont
      (h.stands m hr ((Relaxation.facts hr).test hf)) hv w vf hr' ht n hn x
    rw [h.zero] at l
    have r0 := hr'.1
    refine l.trans ?_
    gcongr
    exact le_max_of_le_right (le_max_of_le_right (le_max_right ..))

lemma Ready.agrees : Agrees g B ρ f := by
  obtain ⟨m⟩ := Face.exists_face k
  obtain ⟨v,hv⟩ := stride
  obtain ⟨d,hd⟩ := hf.span
  have h := (hr.ignite hf).1
  exact ⟨h.toHeatPath,(h.ribbon hr hf h.zero m).cont hv (hr.buoy.vine d)
    (by rw [h.zero]; exact hr.buoy.veil hd) h.cont, fun _ ht _ hg cg =>
      hr.buoy.unique hg (h.square ht) cg (h.cont _ ht)⟩

lemma Ready.facts : HeatFacts g B ρ f := by
  obtain ⟨w,l⟩ := hr.ignite hf
  have b := hr.buoy
  have af {t} (ht : 0 ≤ t) := w.adm hr hf ht
  have z := Relaxation.facts hr
  have evi {h} (hh : Admissible g ρ h) {t} (ht : 0 ≤ t) :
      d₂ g p (flow f t) h ^ 2 + 2 * t * B.J p (flow f t) ≤
        d₂ g p f h ^ 2 + 2*t*B.J p h := by
    have i := ((Variational.facts hr (z.test hf)).trace w.toHeatPath).last
      w.zero (z.test hh) ht
    rw [price,price,z.eq hh,z.eq (af ht)] at i
    exact i
  have clip {h} (hh : Admissible g ρ h) {t} (ht : 0 ≤ t) :
      d₂ g p (flow f t) h ^ 2 ≤ d₂ g p f h ^ 2 + 2*t*B.J p h :=
    (le_add_of_nonneg_right (mul_nonneg (by positivity : 0 ≤ 2*t)
      (show 0 ≤ B.J p (flow f t) from ENNReal.toReal_nonneg))).trans (evi hh ht)
  refine ⟨l,@af,?_,@evi,?_,?_⟩
  · intro t ht
    obtain ⟨_,h⟩ := (af ht).span
    exact (b.veil h).lip
  · intro h hh t ht
    refine (d₂_triangle b.coast (w.square ht) (z.test hh).toSquare (z.test hf).toSquare).trans ?_
    rw [d₂_comm _ _ h]
    have c := d₂_nonneg g p f h
    have n : 0 ≤ B.J p h := ENNReal.toReal_nonneg
    have d : d₂ g p (flow f t) h ≤ d₂ g p f h + √(2*t*B.J p h) := by
      refine le_of_sq_le_sq ((clip hh ht).trans ?_) (by positivity)
      rw [add_sq,Real.sq_sqrt (by positivity)]
      exact add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl
    linarith
  · intro hu t ht x
    have same (y) : dist (flow f t y) (f y) = dist (flow f t x) (f x) := by
      obtain ⟨a,b,ha,hb,e,rfl⟩ := hu x y
      rw [l.eqv a ha hb e ht x, e x,b.dist_eq]
    have := Harbor.finite b.coast
    have pos : 0 < g.area.real univ :=
      ENNReal.toReal_pos (isOpen_univ.measure_pos _ ⟨p x,trivial⟩).ne' (measure_ne_top _ _)
    apply Real.le_sqrt_of_sq_le
    rw [mass, ← mul_div_assoc, le_div_iff₀ pos,
      ← d₂_sq_const g b.coast.reg.surj same]
    simpa [d₂_self] using clip hf ht

end

lemma Agreement.of_prerequisites : Agreement.{u} where
  agrees hr _ hf := hr.agrees hf

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
