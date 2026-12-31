module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Kit

/-! # Provisioning -/

public section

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

theorem kit
    [ProvisionAPI] [KernelAPI] [Jet.SpecializationAPI] [Jet.ExtendedDegreeAPI]
    (h : Fair l m) : Kit l m where
  toProvision := h.provision
  sections := h.provision.setup.good.sectionLaws
  pair := h.provision.setup.good.pair h.provision.setup.good
  spec := h.provision.setup.specializationLaws h.full
  estLaws := h.provision.setup.extendedDegreeLaws h.full

end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
