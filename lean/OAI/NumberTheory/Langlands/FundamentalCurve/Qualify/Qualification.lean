module

public import OAI.NumberTheory.Langlands.FundamentalCurve.IntervalCover
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.PhaseTheorem
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.RealizeAPI

/-!
# Qualification theorem
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Filter

/-- Simultaneous conclusions of qualification and motion for an arbitrary
horizontal cover, with any given scalar tape. The same prime set on the
amplified tape. In particular jet crossings on it are at *all* those primes;
the cofinite qualification on motions concerns motions and local phase rules,
not the jet crossings. All in the same arithmetic, no extension needed. -/
def Qualification : Prop :=
  ∀ (B : Base) [B.Valid] [B.R.NeutralTensor]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
    {D : B.R.wires.SubRightAct (TimeGroup G)},
    IntervalCover B D →
    ∀ {L} {t : Tape B.P L}, t.Valid → t.Full → t.uses ∈ cofinite →
    ∃ C : B.R.Bundle, C.Neutral ∧ C.rank = 1 ∧ (t.amplify C).Full ∧
      ∃ (l : (t.amplify C).Label G) (m : PrimeMotion B.P G),
        m.retained ∈ cofinite ∧ l.Phase m ∧ D ≤ m.D ∧
          Jet.Phased l m ∧ Jet.Recovered l D

theorem qualification [CoverCriterionAPI] [RealizeAPI] (h : Jet.CoverTheorem) :
    Qualification := by
  intro B _ _ G _ _ _ _ _ D hd L t ht hf hc
  have hd := (CoverCriterionAPI.iff B D).1.mpr hd
  obtain ⟨C,n,r,f,l,m,c,p,i⟩ := RealizeAPI.single B hd ht hf hc
  exact ⟨C,n,r,f,l,m,c,p,i,h B hd f p i⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
