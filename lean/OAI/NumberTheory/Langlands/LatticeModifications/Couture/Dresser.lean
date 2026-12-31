module

public import OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress
public import OAI.NumberTheory.Langlands.ModelProperties

/-!
Supply horizontal rank actors. It is enough to have a system with
independent rectangles, and universal transversality at the fixed rank,
plus the pack hypotheses. We can also prescribe the realization.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Couture

open scoped Ac

class Dresser : Prop where
  make {K : Ac.{0}} [Tensor K] [QLinear K] {R : Store.{0}} {b : ChartBook R}
      {M : PackOn b K} {r : K → ℝ} {S : WireSys K} [S.Independent]
      (hm : S.mass = r) (ht : S.HasTransverse)
      (hs : M.Small r) (hc : M.Cofinal r) :
    Nonempty (RankDress S M) ∧ ∀ m, ∃ d : RankDress S M, d.m = m

theorem RankDress.produce [Dresser]
    {K : Ac.{0}} [Tensor K] [QLinear K] {R : Store.{0}} {b : ChartBook R}
    {M : PackOn b K} {r : K → ℝ} {S : WireSys K} [S.Independent]
    (hm : S.mass = r) (ht : UniversalTransverse r)
    (hs : M.Small r) (hc : M.Cofinal r) :
    Nonempty (RankDress S M) :=
  (Dresser.make hm (ht.hasTransverse S hm) hs hc).1

end OAI.NumberTheory.Langlands.LatticeModifications.Couture
