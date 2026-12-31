module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HStage.Move
public import OAI.NumberTheory.Langlands.WireSys.Sub.IsInclusion.Inclusion
public import OAI.NumberTheory.Langlands.ArithmeticIntersectionsResolutionLift

/-! # Tests via resolution lifts -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

open WireSys

theorem over_inclusion {R : Arith} [R.NeutralTensor] {U V : R.wires.Sub} {c d : Bool}
    {m : BasedMap (U.horiz c).F (V.horiz d).F} (hi : U.IsInclusion V m)
    (h : (U.horiz c).Valid c) (k : (V.horiz d).Valid d) :
    (U.stage c).Over (V.stage d) m.toBasedTMap := by
  intro X p
  obtain ⟨p,rfl⟩ := h.full p
  erw [hi.cut, h.realize_cut, k.realize_cut]
  rfl

theorem rank_of_lifts [BasedTestAPI] {C : Ac.{0}} [Tensor C] {S T : WireSys C}
    {M : S.ArithModel} {N : T.ArithModel} {c : Bool} (full : M.Full)
    (g : M.F.FormGenerates c) {m : BasedTMap M.F N.F} {f : S.Emb T}
    (lift : M.Lifts N f m) (X) :
    N.R.rank (m.g X) = M.R.rank X := by
  rw [← one_mul (M.R.rank X)]
  refine BasedTestAPI.scales_rank m.toBasedAddMap g.generic ?_ X

  intro Y p
  obtain ⟨p,rfl⟩ := full p
  erw [lift, one_mul]
  exact (N.emb.rk_app (f p)).trans ((f.rk_app p).trans (M.emb.rk_app p).symm)

end OAI.NumberTheory.Langlands.FundamentalCurve
