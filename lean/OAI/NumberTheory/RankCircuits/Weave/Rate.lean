/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Weave.Density
public import OAI.NumberTheory.RankCircuits.Flags.VolView
public import OAI.NumberTheory.RankCircuits.Lens.HMass

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace Station
open Params Chassis Sheets Plates Trial Factory
open HX.Obj

/-- Regularity for comparing horizontal and ordinary weaves in normalized terms. -/
@[trop_unfold] def WeftOK (z : Station) (s : Slot) :=
  z.Live s ∧ s.Good z.d

theorem weftOK (z : Station) {s : Slot} (hs : s.Good z.u) : z.WeftOK s :=
  ⟨z.live hs.1,by trop⟩

variable {z : Station} {s : Slot}

theorem _root_.OAI.NumberTheory.RankCircuits.Square.Params.Live.weft_dim (hs : z.Live s) :
    (z.weftRate s * (z.weft s).dim).val =ₐ[z.d.v] s.nu := by
  rw [z.weft_dim hs]
  simpa only [Scale.R.val_one,one_mul] using (z.rad_sized hs).hl_top hs.warm

namespace WeftOK
variable (hw : z.WeftOK s)
include hw

theorem unit_X : (z.X s).volumeUnit = (z.X s).dim := by
  apply volumeUnit_eq
  rtrop [(z.rad_sized hw.1).dim]

theorem unit_weft : (z.weft s).volumeUnit = (z.weft s).dim := by
  apply volumeUnit_eq
  have r : z.d.Mod (z.weftRate s).val := by unfold weftRate; rtrop
  rtrop only [hw.1.weft_dim, (z.weft s).dim_nonneg, hw, r]

theorem pos_X : 0 < (z.X s).dim := hw.unit_X ▸ volumeUnit_pos _
theorem pos_weft : 0 < (z.weft s).dim := hw.unit_weft ▸ volumeUnit_pos _

theorem compare {x y : z.G.R} (x0 : 0 ≤ x)
    (lo : z.G.res s.b⁻¹ * x ≤ z.weftRate s * y)
    (hi : z.weftRate s * y ≤ z.G.res s.a⁻¹ * x) :
    y / (z.weft s).volumeUnit ≤ z.G.res (s.b/s.a) * (x / (z.X s).volumeUnit) ∧
    x / (z.X s).volumeUnit ≤ z.G.res (s.b/s.a) * (y / (z.weft s).volumeUnit) := by
  let r := z.weftRate s
  let a := z.G.res s.a⁻¹
  let b := z.G.res s.b⁻¹
  let X := (z.X s).dim
  let Y := (z.weft s).dim
  have a0 : 0 < a := by unfold a; rtrop only [hw]
  have b0 : 0 < b := by unfold b; rtrop only [hw]
  have x' : 0 < X := hw.pos_X
  have y' : 0 < Y := hw.pos_weft
  have r0 : 0 < r := weftRate_pos hw.1
  obtain ⟨l,u⟩ : b*X ≤ r*Y ∧ r*Y ≤ a*X := z.weft_bounds hw.1
  have ratio : z.G.res (s.b/s.a) = a / b := by
    rw [← inv_div_inv]
    unfold a b
    apply Scale.res_div <;> rtrop only [hw]
  rw [hw.unit_X,hw.unit_weft,ratio,
    ← mul_div_mul_left y Y r0.ne']
  constructor
  · rw [div_mul_div_comm]
    exact div_le_div₀ (mul_nonneg a0.le x0) hi (mul_pos b0 x') l
  · rw [← div_le_iff₀' (div_pos a0 b0),div_eq_mul_inv (x/_),inv_div,mul_comm (x/_),
      div_mul_div_comm]
    have nn : 0 ≤ r*y := (mul_nonneg b0.le x0).trans lo
    exact div_le_div₀ nn lo (mul_pos r0 y') u

end WeftOK
end Station
end OAI.NumberTheory.RankCircuits.Square
