module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Fold.Fold
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Board

/-! # A fold is realized on grid and board -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Fold

open Sites CategoryTheory

variable {k : Type} [Field k] {G : Ground} {g : Game G k} {c : Context G.Z}

theorem exists_grid (f : (g.stage c).Fold) (res) :
    ∃ a : g.grid res c ⟶ g.grid res c,
      (g.curve res).subst a = 𝟙 c ∧ coeff (baseMap a) = f.map := by
  obtain ⟨a, ha⟩ := f.exists_arrow
  exact ⟨(g.curve res).fiberMap a, rfl, by rw [Frame.baseMap_fiberMap]; exact ha⟩

theorem exists_board (f : (g.stage c).Fold) (res sep) :
    ∃ a : g.board res sep c ⟶ g.board res sep c, coeff (baseMap a) = f.map := by
  obtain ⟨a, e, ha⟩ := f.exists_grid res
  exact ⟨(g.curve res).stageArr a (by
    rw [e, Category.id_comp]
    exact (g.curve res).agree_refl _ _), ha⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Stage.Fold
