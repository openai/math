module
public import OAI.NumberTheory.ShaFiniteness.Initial.Meter.Shade
public import OAI.NumberTheory.ShaFiniteness.Initial.Meter.Stereo
public import OAI.NumberTheory.ShaFiniteness.Initial.Play
public import OAI.NumberTheory.RankCircuits.Rectangle.Routing

/-!
# Lane resolution of the identity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init.Play

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

open OAI.NumberTheory.EllipticRank.Casting.StageSize ScaleSeq IPred

instance small_hall (h : Hall) : floorG.Small h.I where
  finite := inferInstance
  mod := by trop [h.bound]

variable (u : Play) {x : ℝˢ}

theorem shade_pass (hx : u.z.Width x) (p) : u.z.Pass x x (u.shade p) := by
  refine ⟨hx, hx, NF.ok_panelMask .., ?_⟩
  unfold Params.ht Setup.shade
  rw [NF.ht_panelMask, zero_div, add_zero]
  trop

theorem pane_pass (hx : u.z.Width x) (i) : u.z.Pass x x (u.pane i) :=
  u.shade_pass hx _

theorem swapMat_pass (hx : u.z.Width x) (i j) : u.z.Pass x x (u.swapMat i j) := by
  refine ⟨hx, hx, NF.ok_pm .., ?_⟩
  unfold Params.ht Setup.swapMat Setup.swing
  rw [NF.ht_pm, zero_div, add_zero]
  trop

theorem lane_vx_zero (hx : u.z.Width x) : u.z.vx x x 0 = 0 :=
  u.z.vx_zero (by simpa only [u.shade_empty] using u.shade_pass hx emptyP)

def lane (x) (i) := u.z.vx x x (u.pane i)
def flip (x) (i j) := u.z.vx x x (u.swapMat i j)

@[legal] theorem legal_lane (x) : Legal (u.lane x) := by unfold lane; legal

theorem sum_lane (hx : u.z.Width x) : (∑ₕ i, u.lane x i) = Hom.id _ := by
  have e := Hom.sum_of_steps (fun p => u.z.vx x x (u.shade p)) (u.lane x)
    (fun p i hi => by
      rw [u.shade_plus hi, u.z.vx_add (u.pane_pass hx i) (u.shade_pass hx p)]
      rfl)
  rw [u.shade_full, u.shade_empty, u.lane_vx_zero hx, add_zero, u.z.vx_one hx] at e
  exact e.symm

theorem stereo (hx : u.z.Width x) : Stereo (u.lane x) (u.flip x) where
  legal_p := u.legal_lane x
  full := u.sum_lane hx
  square i := by
    unfold lane
    rw [←u.z.vx_mul (u.pane_pass hx i) (u.pane_pass hx i), u.pane_square]
  disj {i j} h := by
    unfold lane
    rw [←u.z.vx_mul (u.pane_pass hx i) (u.pane_pass hx j), u.pane_disj h, u.lane_vx_zero hx]
  inj i j := by
    have s := u.swapMat_pass hx i j
    have eq : (u.flip x i j).comp (u.flip x i j) = Hom.id _ := by
      unfold flip
      rw [←u.z.vx_mul s s, u.swapMat_sq, u.z.vx_one hx]
    intro _ a b h
    simpa [← Hom.comp_apply, eq] using congrArg (fun t => u.flip x i j t) h
  move i j := by
    unfold flip lane
    have s := u.swapMat_pass hx i j
    rw [←u.z.vx_mul s (u.pane_pass hx i), ←u.z.vx_mul (u.pane_pass hx j) s, u.swapMat_pane]

end OAI.NumberTheory.ShaFiniteness.Init.Play
