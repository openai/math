module

public import OAI.NumberTheory.Langlands.Provision
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SpecializationAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.ExtendedDegreeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.SlotsSetup

/-! # Vertical renewal: provisioning a single arithmetic -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Voucher

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G}

variable (l m)

/-- Facts for the source side of vertical renewal. -/
structure Kit : Prop extends Provision l m false where
  sections : (jetSource l).SectionLaws m.sample
  pair : (jetSource l).PairLaws (jetSource l) m.sample
  spec : SpecializationLaws l m.sample
  estLaws : ExtendedDegreeLaws l m.sample

namespace Kit

variable {l m}
variable (k : Kit l m)
include k

theorem slots : l.SlotValid l.slots l.eval l.boxMap :=
  k.prices.slots.valid

theorem box (w) (B : Box L) : l.SlotOK w B.profile :=
  k.slots.ok_box B w

theorem mono {u w f} (hf : l.SlotOK u f) (h : u ≤ w) : l.SlotOK w f :=
  k.slots.mono hf h

end Kit
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
