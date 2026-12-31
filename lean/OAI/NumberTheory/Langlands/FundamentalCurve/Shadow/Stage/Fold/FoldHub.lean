module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Fold.FoldBoard
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Hub

/-! # A fold is realized on a hub -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Fold

open Sites CategoryTheory Game

variable {k : Type} [Field k] {G : Ground} {g : Game G k} {n : ℕ} {b : Bunch G.Z n}

/-- As in `Cut.exists_move`. -/
theorem exists_hub (f : (g.stage b.c).Fold) (Q : g.Cut b.c)
    (h : Q.ker = g.clusterIdeal b) :
    ∃ a : Q.hub ⟶ Q.hub, (coeff (baseMap a)).comp Q.val = Q.val.comp f.map := by
  obtain ⟨u, eu, hu⟩ := f.exists_grid false
  have e : (g.curve false).subst (Q.incl ≫ u) = 𝟙 b.c := by
    rw [Frame.subst_comp, Q.subst_incl, Category.id_comp, eu]
  obtain ⟨a, ea, ha⟩ := Q.exists_lift (Q.incl ≫ u) (by
    rw [h, clusterIdeal_le_ker_iff, e, ← Q.subst_incl, ← clusterIdeal_le_ker_iff,
      Q.coeff_incl]
    exact le_of_eq h.symm)
  refine ⟨(g.curve false).stageArr a (by
    rw [ea, e, Category.id_comp]
    exact (g.curve false).agree_refl _ _), ?_⟩
  rw [← Q.coeff_incl, ← hu]
  have hh := congrArg baseMap ha
  rw [baseMap_comp, baseMap_comp] at hh
  exact congrArg coeff hh

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Fold
