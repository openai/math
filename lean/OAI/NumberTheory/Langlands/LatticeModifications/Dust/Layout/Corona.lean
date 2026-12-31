module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Coals
public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Layout.Gradient

/-! The absolute overlap estimate for upper signed cuts given
one literal excess estimate (required on Actual only). -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dust.Layout

variable {K : Ac.{0}} [Tensor K] {m : Mill K Badge}
variable {C : Ac.{0}} [Abel C] [Measured C] {F : AF K C} {p : Porthole F}

theorem overlap (s t : Layout m p) (c : Cell Badge) (u v : Sb (F (m.cell c).col))
    (a : s.col c ≤ u) (b : t.col c ≤ v) (h : u ≤ s.pit c) :
    dist u v ≤
      2 * s.error t c + 2 * gap (t.pit c) v + (gap v (t.col c) - gap u (s.col c)) := by
  have n (X : C) (x y : Sb X) : gap x y ≤ dist x y :=
    le_add_of_nonneg_right (gap_nonneg ..)
  have step : gap u v ≤ dist (s.row c) (t.row c) + gap (t.pit c) v :=
    (gap_triangle u (t.pit c) v).trans (add_le_add
      ((gap_mono_left h _).trans ((Mor.gap_pull ..).trans (n _ _ _))) le_rfl)
  have bal : rk (t.col c) - rk (s.col c) ≤ dist (s.col c) (t.col c) := by
    rw [dist_comm]
    apply le_trans _ (n ..)
    unfold gap
    apply sub_le_sub le_rfl (rk_mono inf_le_right)

  change gap u v + gap v u ≤ _
  unfold error
  unfold gap at step ⊢
  rw [inf_comm v u,inf_eq_right.mpr a,inf_eq_right.mpr b]
  linarith [dist_nonneg (x := s.col c) (y := t.col c)]

end OAI.NumberTheory.Langlands.LatticeModifications.Dust.Layout
