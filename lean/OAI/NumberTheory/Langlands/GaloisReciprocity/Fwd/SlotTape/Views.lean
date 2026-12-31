module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Batch
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Payment
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.TangentLens
public import OAI.Probability.Langlands.LawLimit

/-!
# Horizon views

The joint law on marker pairs seen by a horizon probe on a low slot.
For Polish marker spaces. Anchor information computes its rectangles.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open ArithmeticIntersections
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {U : Set Nat.Primes}
    {X : Type} [MeasurableSpace X] {σ : Measure X}
    {t : SlotTape R L X} {B C : Box L} {q : Probe L}
    {p : Nat.Primes} {j : ℤ} {r : ℝ}

namespace SlotTape

open Probability.Langlands

def sampleLens (t : SlotTape R L X) (q : Probe L) (P : PrimePlaces R)
    (B : Box L) (i : Probe.Index) (p : Nat.Primes) : Measure (X × X) :=
  (t.lensPair P p (q.depth B i p) (q.high i) B).law

def samplePair (t : SlotTape R L X) (q : Probe L) (P : PrimePlaces R)
    (U : Set Nat.Primes) (B : Box L) (i : Probe.Index) : Measure (X × X) :=
  (q.batch U B i).mix (t.sampleLens q P B i)

open BoundedContinuousFunction

structure Views [TopologicalSpace X] (t : SlotTape R L X) (q : Probe L)
    (P : PrimePlaces R) (U : Set Nat.Primes) (σ : Measure X)
    (B : Box L) (π : Measure (X × X)) : Prop
    extends LawLimit (t.samplePair q P U B) q.flt π where
  fst : π.map Prod.fst = σ
  snd : π.map Prod.snd = σ
  info {s u : Set X} : MeasurableSet s → MeasurableSet u →
    t.info q s ((t.mark B).cell u) = t.mult * B.mass * π.real (s ×ˢ u)
  weak (f : X × X →ᵇ ℝ) :
    Tendsto (fun i => ∑ p ∈ q.samples U B i, q.sampleWeight B i p *
      ∫ x, f x ∂(t.lensPair P p (q.depth B i p) (q.high i) B).law)
      q.flt (𝓝 (B.mass * ∫ x, f x ∂π))


namespace Informed

variable [LengthComplete R.G] (h : t.Informed q P U σ)
include h

theorem sampleLens_prob (hb : B.mass < t.width) :
    ∀ᶠ i in q.flt, ∀ p ∈ q.samples U B i, IsProbabilityMeasure (t.sampleLens q P B i p) := by
  filter_upwards [h.reads hb] with i hi p hp
  have := h.places.spec (hi p hp).mem
  exact h.lensPair_prob (hi p hp)

theorem sampleInc_top (hb : B.mass < t.width) :
    ∀ᶠ i in q.flt, ∀ E, MeasurableSet E → t.sampleInc q P U ⊤ B E i =
      t.mult * (q.batch U B i).mass * (t.samplePair q P U B i).real E := by
  filter_upwards [h.reads hb, h.probe.batch h.horizon B, h.sampleLens_prob hb]
    with i hi vi pi E hE
  rw [samplePair, vi.mix_real _ E, mul_assoc, vi.mass_avg,
    sampleInc, Probe.total, Finset.sum_div, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have := h.places.spec (hi p hp).mem
    change _ = t.mult * (q.sampleWeight B i p * (t.sampleLens q P B i p).real E)
    rw [h.incident_top (hi p hp), PMeter.measureReal_apply _ hE,
      Arith.rk_sb_bot, sub_zero, h.lensPair_rk_cell (hi p hp) hE,
      h.places.weight (hi p hp).mem, Probe.sampleWeight, Probe.beta, sampleLens]
    field_simp [(q.high i).mass_pos.ne']
  · intro p hp
    have := pi _ hp
    infer_instance

variable [Arith.Excess R] [Arith.IsDense R]

theorem samplePair_marginals (hb : B.mass < t.width) :
    ∀ᶠ i in q.flt, IsProbabilityMeasure (t.samplePair q P U B i) ∧
      (t.samplePair q P U B i).fst = σ ∧ (t.samplePair q P U B i).snd = σ := by
  filter_upwards [h.reads hb, h.probe.batch h.horizon B, h.sampleLens_prob hb]
    with i hi vi pi
  rw [samplePair, Measure.fst, Measure.snd,
    Batch.map_mix _ _ measurable_fst, Batch.map_mix _ _ measurable_snd]
  refine ⟨vi.mix_prob pi, Eq.trans ?_ (vi.mix_const _), Eq.trans ?_ (vi.mix_const _)⟩
  · refine Batch.mix_congr _ fun p hp => ?_
    have := h.places.spec (hi p hp).mem
    exact h.lensPair_map_fst (hi p hp)
  · refine Batch.mix_congr _ fun p hp => ?_
    have := h.places.spec (hi p hp).mem
    exact h.lensPair_map_snd (hi p hp)

theorem exists_views [TopologicalSpace X] [PolishSpace X] [BorelSpace X]
    (hb : B.mass < t.width) : ∃ π, t.Views q P U σ B π := by
  have := h.prob
  have he := h.samplePair_marginals hb
  obtain ⟨π,hl,hf,hs⟩ := LawLimit.of_fixed_marginals he
  have hm := h.probe.mass_batch h.horizon B
  refine ⟨π,hl,hf,hs,?_,?_⟩
  · intro s u ms mu
    have rect := hl.real_rect (he.mono fun _ hi => ⟨hi.2.1.trans hf.symm,hi.2.2.trans hs.symm⟩)
      ms mu
    have e := h.sampleInc_limit h.optic_top hb ms mu
    rw [top_inf_eq] at e
    refine tendsto_nhds_unique e (((hm.const_mul t.mult).mul rect).congr' ?_)
    filter_upwards [h.sampleInc_top hb] with i hi
    exact (hi _ (ms.prod mu)).symm
  · intro f
    refine (hm.mul (hl.integral f)).congr' ?_
    filter_upwards [h.probe.batch h.horizon B, h.sampleLens_prob hb] with i vi pi
    rw [samplePair, vi.integral_mix, vi.mass_avg]
    · rfl
    · intro p hp
      have := pi p hp
      exact f.integrable _

end Informed
end SlotTape
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
