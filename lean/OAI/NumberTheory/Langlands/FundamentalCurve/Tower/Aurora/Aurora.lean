module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.HeightConclusion.TowerConclusion
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Coherence

/-!
# Across both completion conventions
-/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith ED HeightFacts Level

variable [Division] {B : Base} [B.R.NeutralTensor]

structure Aurora (T : Tower B) : Prop where
  facts (L : T.Level) (c) :
    Holds L.D B.heightScalar c
  inclusion {L M : T.Level} (h : L ≤ M) {c c' : Bool} (hc : c ≤ c') :
    ∃ i : BasedMap (L.horiz c).F (M.horiz c').F, L.D.sub.IsInclusion M.D.sub i
  refinement (L M : T.Level) {c c'} (i : BasedMap (L.horiz c).F (M.horiz c').F)
      (hi : L.D.sub.IsInclusion M.D.sub i)
      {d : Type} [Fintype d] {A : Diagram d (L.horiz c).R.B} :
    Family (L.D.sub.scalar B.heightScalar c) A →
    Family (M.D.sub.scalar B.heightScalar c') (A.post i.bundleAF) ∧
      ∀ x, (L.D.sub.hvec B.heightScalar c A x).val =
        (M.D.sub.hvec B.heightScalar c' (A.post i.bundleAF) x).val
  lie_flat (q : LieQuotient T.K) (c) :
    (lie q).stageHeight c = (lie q).height
  extends_stage (L : T.Level) (c) :
    L.height ≤ L.stageHeight c
  action (L : T.Level) (c) (z : L.Z) (v : L.height) (w : L.stageHeight c)
    (he : v.val = w.val) : (L.heightRep.ρ z v).val = ((L.stageRep c).ρ z w).val
  intertwine {L M : T.Level} (h : L ≤ M) {c c' : Bool} (hc : c ≤ c') (z : M.Z)
      (v : L.stageHeight c) (w : M.stageHeight c') (he : v.val = w.val) :
    ((L.stageRep c).ρ (TimeGroup.map (projOfLE h) z) v).val =
      ((M.stageRep c').ρ z w).val
  unary (c) : Dense {v : T.height |
    ∃ (q : LieQuotient T.K) (A : Diagram Unit ((lie q).horiz c).R.B),
      Family ((lie q).D.sub.scalar B.heightScalar c) A ∧
      ((lie q).D.sub.hvec B.heightScalar c A 1).val = v.val}

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
