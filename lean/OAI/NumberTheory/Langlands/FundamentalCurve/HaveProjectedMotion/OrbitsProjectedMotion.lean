module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Restored
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Test

/-! Retained and good primes for arbitrary Lie motions of the tower. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Jet

class HaveProjectedMotion : Prop extends HaveRestoration where
  retained {B : Base} [B.Valid] {T : Tower B} [T.Valid]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsCompactLie G]
    {m : PrimeMotion B.P G} {f : T.Z →ₜ* TimeGroup G}
    (h : T.Proj m f) (hm : m.IsLevel) {p} (hp : p ∈ m.retained) (e : B.P.Eval p)
    {z : T.Z} (hz : z ∈ (T.primePt p e).D) :
      f z ∈ Subgroup.zpowers (pitch p (m.h p e))

  good {B : Base} [B.Valid] {T : Tower B} [T.Valid]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsCompactLie G]
    {m : PrimeMotion B.P G} {f : T.Z →ₜ* TimeGroup G} (h : T.Proj m f)
    (hm : m.IsLevel) {L} {t : Tape B.P L} {l : t.Label G}
    (hl : l.Phase m) (hf : t.Full) {p} (hp : p ∈ t.uses)
    (hgood : goodPrime T.K (FinPlace.ratEquiv.symm p) {k | f (1, k) = 1}) :
      l.LocalAt p (fun e => (f (pitch p (T.primePt p e).displacement)).2)

end OAI.NumberTheory.Langlands.FundamentalCurve
