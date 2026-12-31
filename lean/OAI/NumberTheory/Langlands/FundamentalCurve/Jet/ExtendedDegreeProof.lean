module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.ExtendedDegreeAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.DegreeProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SlotLaws.TapeLoss

/-!
# Degree for covered profiles

At large widths there is a Thick majorant. Its degree is known, hence also degree
for our profile. Then descend once more by radix square.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable {l : t.Label G} {m : Sample P G}
variable {port : Port L}

namespace Docket

variable [Ambient R] (h : Docket l m)
include h
variable {C : R.Bundle} {Y : C.Cut} {f a b : Profile G} {port' : Port L}
variable {u v w k : ℝ} {p q : Nat.Primes}
variable [T2Space G] [SecondCountableTopology G]
variable [Bundle.HaveQLoss R] [TotalKit R] [JetDegreeAPI] [TiltAPI]

theorem paid_of_thick (hy : m.Code C Y) (hf : l.Regular f)
    {g} (hg : port.Thick l w g) (le : f ≤ g) :
    Paid l m port w f C Y := by
  have v := hg.fits.valid
  have z : (port.S t w).Rational (port.F l w 0) := by
    rw [h.slots.zero v]
    exact Bundle.rational_top _
  obtain ⟨r,-,d,-⟩ := h.layers_paid (a := 0) hg.solid hy (h.paid hg hy) bot_le le z
    (h.slots.rational v hf)
  rw [h.gen.layer_zero v, h.slots.zero v, Bundle.rd_top, tsub_zero] at d
  exact ⟨r,d⟩

theorem paid_of_covered (hy : m.Code C Y) (hf : port.Solid l w f) (c : Covered l f) :
    Paid l m port w f C Y := by
  cases port with
  | slot B =>
    exact h.paid_of_thick hy hf.regular (h.thick B w) hf.broad
  | tape =>
    obtain ⟨g,le,hg,a⟩ := c
    obtain ⟨v,hv⟩ := exists_gt (max w g.mass)
    obtain ⟨wv,gv⟩ := max_lt_iff.mp hv
    have s : Port.tape.Thick l v g := ⟨hg,gv,a⟩
    have vw : v ≤ 2*v-w := by linarith
    exact h.square hy.core hf wv.le vw (by ring)
      (h.paid_of_thick hy hf.regular s le) (h.paid_of_thick hy hf.regular (s.up vw) le)

theorem extendedDegree : ExtendedDegreeLaws l m where
  toDegreeLaws := h.degree
  extended c hf f hy := by
    have s := h.paid_of_covered hy ⟨f,hf⟩ c
    exact ⟨s.rational,s.eq,fun l k a b => (h.layers_paid ⟨f,hf⟩ hy s l k a b).2.2.2⟩

end Docket

theorem extendedDegreeAPI [∀ R : Arith, Bundle.HaveQLoss R] [∀ R : Arith, TotalKit R]
    [KernelAPI] [DegreeAPI] [TiltAPI] [JetDegreeAPI] : ExtendedDegreeAPI where
  extendedDegreeLaws h f := (h.docket f ((h.slotLaws f).radLoss h.tape h.label)).extendedDegree

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
