module

public import OAI.NumberTheory.Langlands.RankUL
public import OAI.NumberTheory.Langlands.RawPP.Length.LengthAlg
public import OAI.NumberTheory.Langlands.RankPP.Ranked
public import OAI.NumberTheory.Langlands.RankLimit

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RankUL

open Filter

variable {C : Ac} {I : Type*} {U : UFrame I} {S : I → RankPP C ℝ} {T : RankPP C ℝ}

/-- Rank limit on the lattice of a single wire. -/
def rankLimit (Q : RankPP.UL U S T) (X : C) :
    RankLimit U (fun i => (S i).pred X) (fun _ => 1) (T.pred X) where
  toFun := Q.cls
  map_sup' := Q.cls_sup
  map_inf' := Q.cls_inf
  map_top' := Q.cls_top
  map_bot' := Q.cls_bot
  nonneg := Eventually.of_forall fun _ => zero_le_one
  tendsto_rk' p := by
    simp only [one_mul, RankPP.rk_eq]
    exact Q.tendsto_len p

@[simp] theorem rankLimit_apply (Q : RankPP.UL U S T) (X) (p) :
    Q.rankLimit X p = Q.cls p := rfl

variable {c : I → ℝ} (Q : RankUL U (fun i => c i • (S i).len) T)

/-- Rank limit with scaled inputs. -/
def scaledRankLimit (hc : ∀ᶠ i in U.f, 0 ≤ c i) (X : C) :
    RankLimit U (fun i => (S i).pred X) c (T.pred X) where
  toFun := Q.cls
  map_sup' := Q.cls_sup
  map_inf' := Q.cls_inf
  map_top' := Q.cls_top
  map_bot' := Q.cls_bot
  nonneg := hc
  tendsto_rk' p := Q.tendsto_len p

@[simp] theorem scaledRankLimit_apply (hc) (X) (p) :
    Q.scaledRankLimit hc X p = Q.cls p := rfl

end OAI.NumberTheory.Langlands.RankUL
