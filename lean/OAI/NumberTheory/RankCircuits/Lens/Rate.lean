module
public import OAI.NumberTheory.RankCircuits.Lens.Grid

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096

namespace Slot

/-- Working scale and slot below the finest scale G. -/
@[trop_unfold] def Warm (g G : Scale) (s : Slot) : Prop :=
  s.Mod g ∧ g < G

/-- Calibration condition (very loose). -/
@[trop_unfold] def InRange (G : Scale) (s : Slot) : Prop :=
  s.Mod G ∧ s.a⁻¹ ≤ G.v

variable {g G : Scale} {s : Slot}

theorem Warm.inRange (hs : s.Warm g G) : s.InRange G := by trop

/-- Overall rate factor for horizontal length. 1/a (capped at G so legal). -/
@[trop_unfold] def hrate (G : Scale) (s : Slot) : G.R := G.res (min s.a⁻¹ G.v)

@[legal] theorem legal_hrate (G : Scale) : Legal (hrate G) := by
  change Legal (fun s : Slot => G.res' (min s.a⁻¹ G.v) (by trop))
  legal

theorem hrate_nonneg (G : Scale) (s : Slot) : 0 ≤ s.hrate G := by rtrop

theorem InRange.hrate (hs : s.InRange G) : s.hrate G = G.res s.a⁻¹ := by
  rw [Slot.hrate,min_eq_left hs.2]

/-- Reciprocal cutoff frequency at fraction y of the mesh. -/
@[internal] def fcut (s : Slot) (y : ℝˢ) : ℝˢ := s.a / max y (s.a/s.b)

theorem fcut_of_le {y x : ℝˢ} (xl : s.a ≤ x) (xr : x ≤ s.b) (yx : y ≤ s.a/x) :
    x ≤ s.fcut y := by cash [s.a_pos] unfold [fcut]

theorem fcut_of_ge {y x : ℝˢ} (xl : s.a ≤ x) (yx : s.a/x ≤ y) :
    s.fcut y ≤ x := by cash [s.a_pos] unfold [fcut]

theorem fcut_left {y : ℝˢ} (h : y ≤ 1) : s.a ≤ s.fcut y := by
  cash [s.a_pos,s.lt] unfold [fcut]

theorem fcut_right (s : Slot) (y : ℝˢ) : s.fcut y ≤ s.b := by
  cash [s.a_pos,s.b_pos] unfold [fcut]

theorem fcut_zero (s : Slot) : s.fcut 0 = s.b := by cash [s.a_pos,s.lt] unfold [fcut]

theorem fcut_one (s : Slot) : s.fcut 1 = s.a := by cash [s.a_pos,s.lt] unfold [fcut]

open RateGrid

/-- Mesh-integrated slope through x. -/
theorem InRange.avg_fraction (hs : s.InRange G) {x : ℝˢ} (xl : s.a ≤ x) :
    s.hrate G * avg G (fraction (s.a/x)) = G.res x⁻¹ := by
  have h : s.a/x ≤ 1 := by cash [s.a_pos]
  rw [RateGrid.avg_fraction _ (by trop) h,hs.hrate,
    ← Scale.res_mul (by trop) (by trop),show s.a⁻¹ * (s.a/x) = x⁻¹ by cash [s.a_pos]]

end Slot
end OAI.NumberTheory.RankCircuits.Square
