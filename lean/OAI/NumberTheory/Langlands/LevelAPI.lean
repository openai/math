module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelCoverAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelArtin
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ActQuotient

/-!
# Level theory API

Applied for a prescribed `B : Base`, hypotheses `[B.Valid] [B.R.NeutralTensor]`.
(No need separately for `NeutralTensor` when importing more.)

The composite `LevelAPI` includes:

* levels are covers, and attained;
* the scalar motion is a level;
* skew quotients, realized cofinitely;
* transition criterion, action and exact retained-prime compatibility.

For completion see `FundamentalCurve.TowerAPI`. For existence of towers (including directedness)
see `HaveTower`. For Artin see also the Artin API.
-/

public section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Function TimeGroup Filter

namespace FundamentalCurve

/-- Any skew quotient gives a transition. -/
class SkewQuotientAPI : Prop where
  quotient (B : Base) [B.Valid]
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
      [BorelSpace G] [IsCompactLie G]
      {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H]
      [BorelSpace H] [IsCompactLie H]
      (m : PrimeMotion B.P G) (f : TimeGroup G →ₜ* TimeGroup H) :
    m.IsLevel → TimePreserving f → Surjective f →
    ∃ n : PrimeMotion B.P H, n.IsLevel ∧ m.Transition n f ∧ n.retained ∈ cofinite

section

variable (B : Base) [B.R.NeutralTensor]
    {G : Type} [Group G] [TopologicalSpace G]
    {H : Type} [Group H] [TopologicalSpace H]

/-- Comparison theorem for two Lie levels. -/
structure LevelComparison (m : PrimeMotion B.P G) (n : PrimeMotion B.P H) : Prop where
  quotient {f : TimeGroup G →ₜ* TimeGroup H} :
    m.Transition n f → m.D.QuotientAction n.D f.toMonoidHom
  alpha_eq {f : TimeGroup G →ₜ* TimeGroup H} :
    m.Transition n f → ∀ ⦃p⦄, p ∈ m.retained → p ∈ n.retained →
      ∀ e, f (m.alpha p e) = n.alpha p e
  transition {f : TimeGroup G →ₜ* TimeGroup H} :
    TimePreserving f → n.D.comp f.toMonoidHom ≤ m.D → m.Transition n f

end

class TransitionAPI : Prop where
  comparison (B : Base) [B.Valid] [B.R.NeutralTensor]
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
      [BorelSpace G] [IsCompactLie G]
      {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H]
      [BorelSpace H] [IsCompactLie H]
      (m : PrimeMotion B.P G) (n : PrimeMotion B.P H) :
    m.IsLevel → n.IsLevel → LevelComparison B m n

class LevelAPI : Prop extends
    LevelCoverAPI, LevelAttainmentAPI, ScalarLevelAPI,
    SkewQuotientAPI, TransitionAPI

end FundamentalCurve

open FundamentalCurve

theorem Base.scalar_isLevel (B : Base) [B.Valid] [ScalarLevelAPI] :
    B.P.scalarMotion.IsLevel :=
  ScalarLevelAPI.level B

namespace ArithmeticIntersections.PrimeMotion

variable {B : Base} [B.Valid]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
    {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H]
    [BorelSpace H] [IsCompactLie H]
    {m : PrimeMotion B.P G} {n : PrimeMotion B.P H}
    {f : TimeGroup G →ₜ* TimeGroup H}

theorem IsLevel.quotient [SkewQuotientAPI] (hm : m.IsLevel)
    (hf : TimePreserving f) (hs : Surjective f) :
    ∃ n : PrimeMotion B.P H, n.IsLevel ∧ m.Transition n f ∧ n.retained ∈ cofinite :=
  SkewQuotientAPI.quotient B m f hm hf hs

variable [B.R.NeutralTensor]

theorem IsLevel.cover [LevelCoverAPI] (hm : m.IsLevel) :
    IsCover B m.D :=
  LevelCoverAPI.cover B m hm

theorem IsLevel.attained [LevelAttainmentAPI] (hm : m.IsLevel) :
    m.D.sub.sys.Attained :=
  LevelAttainmentAPI.attained B m hm

variable [TransitionAPI]

theorem IsLevel.comparison (hm : m.IsLevel) (hn : n.IsLevel) :
    LevelComparison B m n :=
  TransitionAPI.comparison B m n hm hn

theorem Transition.quotient (h : m.Transition n f) (hm : m.IsLevel) (hn : n.IsLevel) :
    m.D.QuotientAction n.D f.toMonoidHom :=
  (hm.comparison hn).quotient h

theorem Transition.alpha_eq (h : m.Transition n f) (hm : m.IsLevel) (hn : n.IsLevel)
    {p} (hmp : p ∈ m.retained) (hnp : p ∈ n.retained) (e) :
    f (m.alpha p e) = n.alpha p e :=
  (hm.comparison hn).alpha_eq h hmp hnp e

theorem IsLevel.transition_iff (hm : m.IsLevel) (hn : n.IsLevel) :
    m.Transition n f ↔ TimePreserving f ∧ n.D.comp f.toMonoidHom ≤ m.D :=
  ⟨fun h => ⟨h.toTimePreserving, (h.quotient hm hn).comp_le⟩,
    fun h => (hm.comparison hn).transition h.1 h.2⟩

end ArithmeticIntersections.PrimeMotion
end OAI.NumberTheory.Langlands
