module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SlotTape.PSD
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Passive
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Read
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SlotTape.Views
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.DeltaClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess

/-! Faith on a stage, also after tensoring a passive neutral. -/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage

open Probability.Langlands

open ArithmeticIntersections
open scoped Ac
open Arith

variable (d : Stage)

open BoundedContinuousFunction

variable {t : SlotTape d.R d.L d.M}

theorem theory : d.q.Theory d.P d.U :=
  d.probe.theory d.v.horizon d.pvU

private theorem law_conj : d.c.law.map conj = d.c.law := by
  rw [d.v.law_eq_map]
  rw [Measure.map_map Complex.continuous_conj.measurable d.v.continuousK.measurable]
  have h : conj ∘ (fun x : d.M × d.M => d.K x.1 x.2) =
      (fun x : d.M × d.M => d.K x.1 x.2) ∘ Prod.swap :=
    funext fun _ => inner_conj_symm ..
  rw [h, ← Measure.map_map d.v.continuousK.measurable measurable_swap, Measure.prod_swap]

private def LensLaw (t : SlotTape d.R d.L d.M) : Prop :=
  ∀ {p B C r}, t.Reads d.U p (-1) B C r →
    (t.lensPair d.P p r B C).law.map (fun x => d.K x.1 x.2) =
      (d.P.place p).law.map (fun e => conj (d.c.ρ p e))

private theorem meas_conj {p} (hp : p ∈ d.U) :
    Measurable (fun e => conj (d.c.ρ p e)) :=
  Complex.continuous_conj.measurable.comp (d.v.meas _ hp)

private theorem law_view (v : t.Informed d.q d.P d.U d.σ)
    (h : d.LensLaw t) {B : Box d.L} (fit : B.mass < t.width)
    {π} (l : t.Views d.q d.P d.U d.σ B π) :
    π.map (fun x => d.K x.1 x.2) = d.c.law := by
  have := l.prob
  have := d.v.law_prob
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have hf {μ : Measure ℂ} : AEStronglyMeasurable f μ := f.continuous.measurable.aestronglyMeasurable
  rw [integral_map d.v.continuousK.measurable.aemeasurable hf,
    ← d.law_conj, integral_map Complex.continuous_conj.measurable.aemeasurable hf]
  have hlow := l.weak (f.compContinuous ⟨_, d.v.continuousK⟩)
  have hhigh := d.probe.sample_limit' B (fun a b hab =>
    d.v.iid a b hab (fun z => f (conj z)) (f.continuous.comp Complex.continuous_conj)
      ⟨‖f‖, fun z => by simpa using f.norm_coe_le_norm (conj z)⟩)
  apply mul_left_cancel₀ B.mass_pos.ne'
  exact tendsto_nhds_unique_of_eventuallyEq hlow hhigh (by
    filter_upwards [v.reads fit] with i hi
    refine Finset.sum_congr rfl fun p hp => congrArg (d.q.sampleWeight B i p * ·) ?_
    change (∫ x : d.M × d.M, f (d.K x.1 x.2) ∂_) = _
    rw [← integral_map d.v.continuousK.measurable.aemeasurable hf, h (hi p hp),
      integral_map (d.meas_conj (hi p hp).mem).aemeasurable hf])

private theorem faith_of (v : t.Valid d.P d.U d.σ) (c : t.Cheap d.σ d.q)
    (h : d.LensLaw t) :
    t.Faith d.q d.P d.U d.σ := by
  have g := v.informed d.probe d.v.horizon d.pvU d.theory (fun hs => c.afford hs)
  have he i : ∃ π, (d.q.high i).mass < t.width → t.Views d.q d.P d.U d.σ (d.q.high i) π := by
    by_cases fit : (d.q.high i).mass < t.width
    · obtain ⟨π,l⟩ := g.exists_views fit; exact ⟨π,fun _ => l⟩
    · exact ⟨0,fun h => (fit h).elim⟩
  choose π hπ using he
  have marg : ∀ᶠ i in d.q.flt, IsProbabilityMeasure (π i) ∧ (π i).fst = d.σ ∧ (π i).snd = d.σ :=
    g.fit.mono fun i fit => ⟨(hπ i fit).prob,(hπ i fit).fst,(hπ i fit).snd⟩
  obtain ⟨α, l, l1, l2⟩ := LawLimit.of_fixed_marginals marg
  have law := (l.map d.v.continuousK).eq_of_eventually (g.fit.mono
    fun i fit => d.law_view g h fit (hπ i fit))
  have := l.prob
  refine g.faith ?_ d.c.u d.v.continuous d.v.injective l1 l2 (law.trans d.v.law_eq_map)
  constructor
  intro s u hs hu
  have rect := l.real_rect (by rw [l1,l2]; exact marg.mono fun _ => And.right) hs hu
  apply (rect.const_mul t.mult).congr'
  filter_upwards [g.fit] with i fit
  rw [SlotTape.anchor, (hπ i fit).info hs hu, mul_right_comm _ (d.q.high i).mass,
    mul_div_cancel_right₀ _ (d.q.high i).mass_pos.ne']

variable [EvalRank]

private theorem lensLaw (n) : d.LensLaw (d.T n) :=
  fun g => d.v.lens_law g (d.meas_conj g.mem) (d.v.minus _)

theorem faith (n) : (d.T n).Faith d.q d.P d.U d.σ :=
  d.faith_of (d.valid n) (d.v.cheap n) (d.lensLaw n)

theorem faith_passive [WindowUp] (n) {D : d.R.Bundle} (hd : D.Neutral) (pd : 0 < D.rank) :
    ((d.T n).passive D).Faith d.q d.P d.U d.σ := by
  apply d.faith_of ((d.valid n).passive d.pvU hd pd) ((d.v.cheap n).passive hd pd)
  intro p B C r g
  rw [SlotTape.reads_passive] at g
  rw [(d.valid n).law_lensPair_passive d.pvU pd g]
  exact d.lensLaw n g

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage
