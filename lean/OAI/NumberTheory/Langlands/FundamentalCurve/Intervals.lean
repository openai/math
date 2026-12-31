module

public import OAI.NumberTheory.Langlands.WireSys.Sub.IsInclusion.Inclusion
public import OAI.NumberTheory.Langlands.CategoryEmb
public import OAI.NumberTheory.Langlands.WireSys.ClassifyTransfer
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
public import OAI.NumberTheory.Langlands.WireSys.PullAttained
public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.SubFixAttained

/-!
# Cocycles in horizontal categories

Transfer results to the generic fibers, thus allowing cocycles on arbitrary
intervals rather than only on wires.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open scoped Ac
open ArithmeticIntersections Arith Filter WireSys

class WireIntervalAPI : Prop where
  valid (B : Base) [B.Valid] [B.R.NeutralTensor] (U : B.R.wires.Sub) (c : Bool) :
    (U.horiz c).Valid c
  inclusion (B : Base) [B.Valid] [B.R.NeutralTensor] {U V : B.R.wires.Sub}
    {c c' : Bool} (h : U ≤ V) (hc : c ≤ c') :
    ∃ m : BasedMap (U.horiz c).F (V.horiz c').F, U.IsInclusion V m
  attained (B : Base) [B.Valid] [B.R.NeutralTensor]
    (U : B.R.wires.Sub) [U.sys.Attained] (c : Bool) :
    (U.horiz c).R.wireSys.Attained
  classifies (B : Base) [B.Valid] [B.R.NeutralTensor]
    {U V : B.R.wires.Sub} [U.sys.Attained] [V.sys.Attained] {c c' : Bool}
    {m : BasedMap (U.horiz c).F (V.horiz c').F}
    (hm : U.IsInclusion V m)
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [StandardBorelSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    {K : Type} [Group K] [TopologicalSpace K]
    {Deck : ∀ {X : B.R.N}, V.sys.Label X G → (K →ₜ* G) → Prop}
    (hc : (Sub.inclusion hm.le).Classifies Deck) :
    m.categoryEmb.toEmb.Classifies
      ((Sub.inclusion hm.le).AcrossDeck m.categoryEmb.toEmb
        ((U.horiz c).rightSide (V.horiz c').toArithModel m) Deck)

variable (B : Base) [B.R.NeutralTensor]

section

variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
    {c : Bool} {X : (B.D.sub.horiz c).R.G}

/-- Splitting after inclusion of the scalar category in the system V. -/
structure SplitsIn (p : (B.D.sub.horiz c).R.wireSys.Label (X ⊗ₒ X) G)
    (V : B.R.wires.Sub) : Prop where
  inclusion : ∃ m : BasedMap (B.D.sub.horiz c).F (V.horiz c).F, B.D.sub.IsInclusion V m
  split {c' : Bool} {m : BasedMap (B.D.sub.horiz c).F (V.horiz c').F}
    (hm : B.D.sub.IsInclusion V m) :
    (V.horiz c').R.wireSys.CanSplit (m.g X) (m.categoryEmb.pairLabel p)

end

class IntervalSplitAPI : Prop where
  /-- Scalar cocycles with compact Lie target on arbitrary intervals split at
  levels. This includes horizontal cover splitting as a special case. -/
  continuation (B : Base) [B.Valid] [B.R.NeutralTensor]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
    {c : Bool} {X : (B.D.sub.horiz c).R.G}
    {p : (B.D.sub.horiz c).R.wireSys.Label (X ⊗ₒ X) G}
    (hp : (B.D.sub.horiz c).R.wireSys.IsCocycle X p) :
    ∃ (H : Type) (_ : Group H) (_ : TopologicalSpace H)
      (_ : MeasurableSpace H) (_ : BorelSpace H) (_ : IsCompactLie H)
      (n : PrimeMotion B.P H),
      n.IsLevel ∧ n.retained ∈ cofinite ∧ IsCover B n.D ∧
      SplitsIn B p n.D.sub ∧
      ∀ V : B.R.wires.Sub, V.sys.Attained → n.D.sub ≤ V → SplitsIn B p V

namespace Tower

variable {B} [B.Valid] (T : Tower B) [T.Valid]

/-- Continuation at Lie stages of a given tower. -/
theorem interval_split_lie [IntervalSplitAPI] [LevelAttainmentAPI] [TransitionAPI]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
    {c : Bool} {X : (B.D.sub.horiz c).R.G}
    {p : (B.D.sub.horiz c).R.wireSys.Label (X ⊗ₒ X) G}
    (hp : (B.D.sub.horiz c).R.wireSys.IsCocycle X p) :
    ∃ q, SplitsIn B p (T.motion q).D.sub := by
  obtain ⟨H, g, t, s, b, l, n, hn, -, -, -, h⟩ := IntervalSplitAPI.continuation B hp
  obtain ⟨_, q, f, hf, -⟩ := Valid.exists_proj (T := T) n hn
  exact ⟨q, h _ (Valid.level q).attained (hf.quotient (Valid.level q) hn).sub_le⟩

variable [WireIntervalAPI] [TowerCompletionAPI]

/-- fc:lev:attainment, category of intervals in the tower. Use with
`Sample.IsCauchy.exists_converges` for the sequence formulation. -/
theorem interval_attained (c : Bool) : (T.D.sub.horiz c).R.wireSys.Attained := by
  have := T.complete.attained
  exact WireIntervalAPI.attained B _ _

theorem interval_attained_fix (A : Set T.K) (c : Bool) :
    ((T.D.fiber.fix A).horiz c).R.wireSys.Attained := by
  have : T.D.fiber.sub.sys.Attained := T.complete.attained
  have := T.D.fiber.attained_fix A
  exact WireIntervalAPI.attained B _ _

end Tower

end OAI.NumberTheory.Langlands.FundamentalCurve
