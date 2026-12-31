module

public import OAI.NumberTheory.Langlands.UFrame.Scale
public import OAI.NumberTheory.Langlands.RankLimit
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Rank limit from scaled category limit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

universe u v

variable {I : Type u} (U : UFrame I) (k : I → ℝ) (hk : ∀ i, 0 < k i)
  (C : I → Ac.{v}) [∀ i, Abel (C i)] [∀ i, Measured (C i)] [Serre.Available.{max u v}]
  (X : (U.rankScale k hk C).cat)

def scaleRank : RankLimit U (fun i => Sb (X.rep i)) k (Sb X) where
  toBoundedLatticeHom := (U.rankScale k hk C).subHom X
  nonneg := Filter.Eventually.of_forall fun i => (hk i).le
  tendsto_rk' := U.rankScale_sb k hk C X

theorem scaleRank_apply (x) :
    U.scaleRank k hk C X x = (U.rankScale k hk C).sub X x := rfl

theorem scaleRank_surjective : Function.Surjective (U.scaleRank k hk C X) :=
  (U.rankScale k hk C).sub_surjective X

end OAI.NumberTheory.Langlands.UFrame
