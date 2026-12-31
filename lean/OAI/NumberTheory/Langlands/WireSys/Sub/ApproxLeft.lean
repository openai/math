module

public import OAI.NumberTheory.Langlands.WireSys.Attained
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.RankPP.Transport

public section

namespace OAI.NumberTheory.Langlands.WireSys.Sub

open scoped Ac

variable {C : Ac} [Tensor C] {S : WireSys C} {U : S.Sub} {Y : C} {p : S.pred Y}

theorem approx_of_left
    (h : ∀ ε : ℝ, 0 < ε → ∃ (X : C) (q : S.pred (X ⊗ₒ Y)),
      0 < S.mass X ∧ U.mem q ∧ dist (S.ten.lcyl X p) q < ε * S.mass X) :
    U.Approx p := by
  intro ε he
  obtain ⟨X,q,hx,hq,d⟩ := h ε he
  rw [← S.dist_map_hom (tBraid X Y), S.ten.braid_lcyl] at d
  exact ⟨_, _, hx, U.map _ hq, d⟩

end OAI.NumberTheory.Langlands.WireSys.Sub
