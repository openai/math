module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Restored
public import OAI.NumberTheory.Langlands.PointPersistence

/-! Persistence of the compact orbits under strong extensions. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

namespace Tower

variable [HaveRestoration] [SpectrumPersistenceAPI]
    {B B' : Base} [B.Valid] [B'.Valid]
    (T : Tower B) [T.Valid] [SecondCountableTopology T.K]
    {m : Map B.R B'.R} [(T.map B' m).Valid]

/-- Persistence claims: stabilizers at the canonical lifts (any non-generic point);
and at compact places these lifts intertwine all evaluations and identify
compact orbits. Extended motions at good primes agree. -/
structure OrbitPersistence (h : m.Strong) (hp : B.Preserves B' m) : Prop where
  stabilizer (L : T.Level) (x : L.Pt) (z : L.Z) :
    let y := (L.persistent h hp).liftPt x
    (TimeGroup.map (L.isoMap B' m : L.K →ₜ* (L.map B' m).K)) z • y = y ↔ z • x = x
  lifts (L : T.Level) (v) (e : (B'.compact v).Eval) :
    (L.persistent h hp).liftPt (L.compactPt v (m.eval (B.compact v) _ e)).pt =
      ((L.map B' m).compactPt v e).pt
  onto (L : T.Level) (v) :
    Set.range (fun e => (L.persistent h hp).liftPt (L.compactPt v e).pt) =
      Set.range (fun e => ((L.map B' m).compactPt v e).pt)
  restore (q : LieQuotient T.K) :
    (T.restored q).extend m B'.P = (T.map B' m).restored q

end Tower

class HaveOrbitPersistence : Prop extends HaveRestoration, SpectrumPersistenceAPI where
  persists {B B' : Base} [B.Valid] [B'.Valid]
      (T : Tower B) [T.Valid] [SecondCountableTopology T.K]
      {m : Map B.R B'.R} (h : m.Strong) (hp : B.Preserves B' m) :
    letI := T.map_valid h hp
    T.OrbitPersistence h hp

end OAI.NumberTheory.Langlands.FundamentalCurve
