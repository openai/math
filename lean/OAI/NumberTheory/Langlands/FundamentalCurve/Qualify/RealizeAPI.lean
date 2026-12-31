module

public import OAI.NumberTheory.Langlands.CompactBasic
public import OAI.NumberTheory.Langlands.Cover
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationPhase
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tensor
public import Mathlib.Order.Filter.CardinalInter

/-!
# Simultaneous realization via amplification (statement)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Filter Cardinal

/-- Amplified realization of a cover, simultaneously for covers of its
Lie quotients. Used also with identity quotient. -/
class RealizeAPI : Prop where
  simultaneous (B : Base) [B.Valid] [B.R.NeutralTensor]
    {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K]
    [BorelSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
    [SecondCountableTopology K]
    {D : B.R.wires.SubRightAct (TimeGroup K)}
    (hd : IsCover B D)
    {L} {t : Tape B.P L} (ht : t.Valid) (hf : t.Full) (hc : t.uses ∈ cofinite) :
    ∃ C : B.R.Bundle, C.Neutral ∧ C.rank = 1 ∧ (t.amplify C).Full ∧
      ∃ F : Filter ((t.amplify C).Label K), F.NeBot ∧
        CardinalInterFilter F (Order.succ 𝔠) ∧
        (∀ᶠ l in F, l.Valid) ∧
        ∀ {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
          [BorelSpace G] [IsCompactLie G] (q : K →ₜ* G), Function.Surjective q →
          ∀ {D' : B.R.wires.SubRightAct (TimeGroup G)},
          IsCover B D' → D'.comp (TimeGroup.map q).toMonoidHom ≤ D →
          ∀ᶠ l in F, ∃ m : PrimeMotion B.P G,
            m.retained ∈ cofinite ∧
            (Tape.Label.mk fun A w s ↦ l.cell A w (q ⁻¹' s)).Phase m ∧ D' ≤ m.D

/-- Given the cover of a Lie level, gives the prescribed amplification
leading to 'fc:lev:amplify'. Given a cover with no level yet, gives the
motion and label for 'fc:lev:realize'. -/
theorem RealizeAPI.single [RealizeAPI] (B : Base) [B.Valid] [B.R.NeutralTensor]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
    {D : B.R.wires.SubRightAct (TimeGroup G)}
    (hd : IsCover B D)
    {L} {t : Tape B.P L} (ht : t.Valid) (hf : t.Full) (hc : t.uses ∈ cofinite) :
    ∃ C : B.R.Bundle, C.Neutral ∧ C.rank = 1 ∧ (t.amplify C).Full ∧
      ∃ (l : (t.amplify C).Label G) (m : PrimeMotion B.P G),
        m.retained ∈ cofinite ∧ l.Phase m ∧ D ≤ m.D := by
  obtain ⟨C, n, r, f, F, ne, _, _, all⟩ := RealizeAPI.simultaneous B hd ht hf hc
  obtain ⟨l, m, h, p, e⟩ :=
    (all (ContinuousMonoidHom.id G) Function.surjective_id hd D.comp_id.le).exists
  exact ⟨C, n, r, f, l, m, h, p, e⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
