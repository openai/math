module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleOptimization
public import OAI.NumberTheory.Langlands.FundamentalCurve.Extension.Transport
public import OAI.NumberTheory.Langlands.FundamentalCurve.RunnerMorph
public import OAI.NumberTheory.Langlands.Prices
public import OAI.NumberTheory.Langlands.FundamentalCurve.PhaseCarriesAPI.PhaseCarries
public import OAI.NumberTheory.Langlands.FundamentalCurve.SlotSetup.SetupHeight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.MotionHeight

/-!
# Horizontal inclusions for runner morphisms
-/

public section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Arith ED FundamentalCurve

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {R S : Arith} [R.Full] [S.Full] {P : PrimePlaces R} {Q : PrimePlaces S}
variable {L : ℝ} {t : Tape P L} {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {t' : Tape Q L} {l' : t'.Label G} {m' : PrimeMotion Q G} {s' : Scalar S}
variable {f : Map R S}

variable [SetupPricesAPI]

lemma ArithmeticIntersections.Tape.Label.UnitPhase.heightSetup [Jet.SetupAPI] [OptimizationAPI]
    (p : l.UnitPhase m) (hs : s.Valid) {c : Bool} (hc : c = true → R.FormComplete) :
    m.D.HeightSetup s c := by
  have := p.prices.ambient
  exact (p.toPhase.slotSetup p.full).heightSetup hs c hc

lemma FundamentalCurve.Extension.regular [Jet.SetupAPI] [OptimizationAPI] (p : l.UnitPhase m) :
    m.D.sub.Regular := by
  have := p.prices.ambient
  exact (p.toPhase.slotSetup p.full).good.optimizerLaws.D_regular

namespace FundamentalCurve

open Extension

lemma PhaseMorph.carries [PhaseCarriesAPI] (h : PhaseMorph f l m l' m') :
    h.strong.wireEmb.Carries m.D m'.D := by
  have := h.left.prices.ambient
  have := h.right.prices.ambient
  exact PhaseCarriesAPI.carries h.strong h.left.toPhase h.left.full h.right.toPhase h.right.full
    h.place h.retained h.motion

variable [Division] [Division.Laws] [PencilExtension.{0}]
  [ResolutionAPI false] [BasedLiftAPI false] [BasedTestAPI] [BasedUniqueAPI]
  [HeightAPI] [Jet.SetupAPI] [OptimizationAPI] [PhaseCarriesAPI]

lemma RunnerMorph.embedding (h : RunnerMorph f l m s l' m' s') :
    ∃ i : m.heightRep s false →ₗᵢ[ℂ] m'.heightRep s' false, ∀ z x,
      i ((m.heightRep s false).ρ z x) = (m'.heightRep s' false).ρ z (i x) := by
  have hs : m.D.HeightSetup s false := h.left.heightSetup h.left_valid (by simp)
  have ht : m'.D.HeightSetup s' false := h.right.heightSetup h.right_valid (by simp)
  obtain ⟨_,hm⟩ := exists_lift h.toPhaseMorph.carries
    (valid_horiz hs.form) (valid_horiz ht.form) le_rfl
  obtain ⟨_,hi⟩ := relates_actual hs ht h.scalar hm
  exact ⟨_, hi.equiv⟩

end FundamentalCurve
end OAI.NumberTheory.Langlands
