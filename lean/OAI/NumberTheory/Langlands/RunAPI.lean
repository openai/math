module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.IsLevel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.MotionHeight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RunSetup.Setup
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.Base.Prime
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SpectraDefs
public import OAI.NumberTheory.Langlands.HilbRep.Attains
public import OAI.NumberTheory.Langlands.TimeMode.ModeCost

/-!
# Lie-level setup and attainment
-/

public section

namespace OAI.NumberTheory.Langlands

open FundamentalCurve

open ArithmeticIntersections ED

namespace FundamentalCurve

/-- Every level of the base admits a unit phase satisfying
the hypotheses of renewal. -/
class RunAPI : Prop where
  exists_runSetup
      {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
      [MeasurableSpace G] [BorelSpace G]
      {B : Base} [B.Valid] {m : PrimeMotion B.P G} :
    m.IsLevel → ∃ (t : Tape B.P (1/50)) (l : t.Label G), l.RunSetup m

/-- The lower bound input to `fc:alignment:real-thm`. -/
class AttainmentAPI [Division] : Prop where
  attains
      {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
      [MeasurableSpace G] [BorelSpace G]
      {B : Base} [B.Valid] [B.R.NeutralTensor] {m : PrimeMotion B.P G}
      (hm : m.IsLevel) (p : TimeMode G)
      (hp : 0 < p.cost (modeMeasure m.retainedᶜ m.law)) :
    (m.heightRep B.scalar false).Attains p (4 * p.cost (modeMeasure m.retainedᶜ m.law))

end FundamentalCurve

theorem ArithmeticIntersections.PrimeMotion.IsLevel.exists_runSetup [RunAPI]
    {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G]
    {B : Base} [B.Valid] {m : PrimeMotion B.P G} (hm : m.IsLevel) :
    ∃ (t : Tape B.P (1/50)) (l : t.Label G), l.RunSetup m :=
  RunAPI.exists_runSetup hm

namespace HilbRep.Attains

variable {G : Type*} [Group G] [TopologicalSpace G]
  {V : HilbRep (TimeGroup G)} {p : TimeMode G} {d d' : ℝ}

lemma mono (h : V.Attains p d) (h' : d' ≤ d) : V.Attains p d' := by
  obtain ⟨ι, _, x, hd, hx⟩ := h
  exact ⟨ι, inferInstance, x, h'.trans hd, hx⟩

lemma of_nonpos (hd : d ≤ 0) : V.Attains p d :=
  ⟨Fin 0, inferInstance, 0, by simpa using hd,
    linearIndependent_empty_type, fun i => Fin.elim0 i⟩

end HilbRep.Attains
end OAI.NumberTheory.Langlands
