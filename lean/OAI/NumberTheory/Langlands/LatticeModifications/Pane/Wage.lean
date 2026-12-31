module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pane.End
public import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Tape

/-!
# Elementary properties of endpoint strips
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pane

open Filter Topology

theorem Grid.aperture_mono (g : Grid) : Monotone g.aperture :=
  fun _ _ h => add_le_add le_rfl (div_le_div_of_nonneg_right h g.t_pos.le)

theorem Grid.aperture_diff (g : Grid) (x y : ℝ) :
    (g.aperture x - g.aperture y)*g.T = x-y := by
  rw [sub_mul,g.ap_mul,g.ap_mul,add_sub_add_right_eq_sub]

theorem Zoom.aperture_limit {j : ℝ} {p : ℕ → Grid} (w : Zoom j p) (x : ℝ) :
    Tendsto (fun n => (p n).aperture x) atTop (𝓝 j) := by
  simpa [Grid.aperture] using
    w.aim.add ((tendsto_const_nhds (x:=x)).div_atTop w.depth)

end OAI.NumberTheory.Langlands.LatticeModifications.Pane
