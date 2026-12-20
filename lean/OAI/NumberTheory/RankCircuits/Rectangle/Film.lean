/- Changed for OAI.NumberTheory.EllipticRank: station refactoring. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Crop
public import OAI.NumberTheory.RankCircuits.Rectangle.Sheets

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open HX
set_option synthInstance.maxSize 4096

namespace Params
variable (z : Params)
theorem B_pos : 0 < z.B := by unfold B; rtrop
end Params

theorem Chassis.free_red₂ (z : Chassis) {p A} (hp : z.Has p) (U : z.C.Zone A) :
    (z.red₂ p U).obj.Free (2*z.B) U.dim :=
  z.Q.free_red hp _

namespace Sheets

section
variable {plain : Bool} (z : Sheets plain)

theorem free_V₂_dim {p} (hp : z.Has p) (x) :
    (z.V₂ x p).Free (2*z.B) (z.V x).dim := by
  let D : (z.red₂ p (z.v x)).obj.Sub := ⟨z.den₂ p, bot_le, z.den₂_le p x⟩
  have d : D.obj.Free (2*z.B) z.den.dim := by
    change (z.den₂ p).obj.Free (2*z.B) _
    rw [← z.red_den p]
    exact z.free_red₂ hp _
  exact (Obj.Sub.free_obj.mp d).quo (z.free_red₂ hp _)

theorem free_Vy_dim {p} (hp : z.Has p) (x) :
    (z.Vy x p).Free z.B (z.V x).dim :=
  (z.free_V₂_dim hp x).crop (half_pos z.B_pos).le z.B_pos.le (show z.B/2 + z.B ≤ 2*z.B by linarith [z.B_pos])

theorem slice_surj (x p) : (z.slice x p).Surjective :=
  Obj.Sub.proj_surjective _

end
variable (z : Sheets true)

theorem free_V₂' {p} (hp : z.Has p) (x) :
    (z.V₂ x p).Free (2*z.B) (z.v x).dim :=
  z.free_red₂ hp _

theorem free_Vy' {p} (hp : z.Has p) (x) :
    (z.Vy x p).Free z.B (z.v x).dim :=
  (z.free_V₂' hp x).crop (half_pos z.B_pos).le z.B_pos.le (show z.B/2 + z.B ≤ 2*z.B by linarith [z.B_pos])

end Sheets
end OAI.NumberTheory.RankCircuits.Square
