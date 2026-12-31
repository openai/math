module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Structure
public import OAI.NumberTheory.Langlands.FundamentalCurve.LampTest.Craft
public import OAI.NumberTheory.Langlands.FundamentalCurve.WireClass.Illustrated
public import OAI.NumberTheory.Langlands.FundamentalCurve.WireClass.Repletion

/-!
# Statement package for point structure

Papers 2, supplied manuscript: Theorems fc:orb:clarity, fc:orb:structure,
fc:stack:spectrum.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Filter Topology

/-- Like ThinStep except no height bound. -/
def ColorStep {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (J : Subgroup G) (a : Profile G) (ε : ℝ) : Prop :=
  open Classical in
  (∀ t g, a (t,g) = if g ∈ J then a (t,1) else 0) ∧
  (∀ t, a (t,1) ≠ 0 → |t.toAdd| ≤ ε)

variable {B : Base} [B.R.NeutralTensor]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]


structure CompleteFixed (m : PrimeMotion B.P G) (J : Subgroup G)
    (D : B.R.wires.SubRightAct Pure) : Prop extends FixedStructure m J D where
  illustrated (W : WireClass B.R) : W.Illustrated D
  kernel' {t : Tape B.P (1/50)} {l : t.Label G} (full : t.Full) (ph : l.Phase m)
      {a ε} (ha : ColorStep J a ε) :
    ∀ᶠ w in atTop, ∃ n : (t.T w).Neutral, D.sub.mem (X := n.inN) (l.kernel w a)
  determination' {t : Tape B.P (1/50)} {l : t.Label G}
      (full : t.Full) (ph : l.Phase m) (x y : D.Pt) :
    (∀ ε : ℝ, 0 < ε → ∃ a : Profile G, 0 < a.mass ∧ ColorStep J a ε ∧
      ∃ᶠ w in atTop, ∀ n : (t.T w).Neutral,
        D.wsp x (X := n.inN) (l.kernel w a) = D.wsp y (X := n.inN) (l.kernel w a)) → x = y

structure CompleteLie (m : PrimeMotion B.P G) : Prop where
  illustrated (W : WireClass B.R) : W.Illustrated m.D
  tests {t : Tape B.P (1/50)} {l : t.Label G} (full : t.Full) (ph : l.Phase m) :
    LampTest.Craft l ∧ ∀ ⦃B f⦄, LampTest l B f →
      ∀ᶠ w in atTop, (t.T w).Rational (l.kernel w f)
  fixed [Finite G] (J : Subgroup G) : ∃ D, CompleteFixed m J D

  determination {t : Tape B.P (1/50)} {l : t.Label G}
      (full : t.Full) (ph : l.Phase m) (x y : m.D.Pt) :
    (∀ U ∈ 𝓝 (1 : TimeGroup G), ∃ a : Profile G, 0 < a.mass ∧
      Function.support a.toFun ⊆ U ∧
      ∃ᶠ w in atTop, ∀ n : (t.T w).Neutral,
        m.D.wsp x (X := n.inN) (l.kernel w a) = m.D.wsp y (X := n.inN) (l.kernel w a)) → x = y

class PointTheorems : Prop extends StructureAPI, HaveSpectrum where
  liePlus {B : Base} [B.R.NeutralTensor] [B.Valid]
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
      [BorelSpace G] [IsCompactLie G]
      {m : PrimeMotion B.P G} :
    m.IsLevel → CompleteLie m
  towerPlus {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid] (L : T.Level)
      (W : WireClass B.R) : W.Illustrated L.D
  resolution : ResolutionAPI false

end OAI.NumberTheory.Langlands.FundamentalCurve
