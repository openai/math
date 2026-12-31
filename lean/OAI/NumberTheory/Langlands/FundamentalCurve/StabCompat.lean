module

public import OAI.NumberTheory.Langlands.OrbitsPlaceLabel
public import OAI.NumberTheory.Langlands.Conj

/-!
# Compatibility of finite-level labeling

At the full tower, fixing a place via a tangent fixes an arithmetic sector
or archimedean conjugation.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open _root_.NumberField Tower

class HaveStabCompat : Prop extends HaveStabilizers, HaveCompact where
  place_eq_sector {B : Base} [B.Valid] (T : Tower B) [T.Valid]
      (p : Nat.Primes) (e : B.P.Eval p) (F : GField) :
    ((Level.full : T.Level).compactPt (some p) e).asPlacePt.place F.base = B.sector p e F
  place_conj {B : Base} [B.Valid] (T : Tower B) [T.Valid]
      (e : B.infinity.Eval) (F : GField) :
    ∃ w : InfinitePlace F,
      ((Level.full : T.Level).compactPt none e).asPlacePt.place F.base = w ∧
      ComplexEmbedding.IsConj w.embedding (B.conj F e)

namespace Tower

export HaveStabCompat (place_eq_sector place_conj)

end Tower

end OAI.NumberTheory.Langlands.FundamentalCurve
