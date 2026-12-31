module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Marker
public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Request
import OAI.NumberTheory.Langlands.BandMeasure
import Mathlib.Tactic.FieldSimp

/-!
# Single-marker arithmetic in request units
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sight

open Restr

variable {K P : GField}

theorem Marker.request_short (r : Request K P) (m : Marker K.G) :
    r.world.Short m.band := by
  unfold World.Short Band.span Marker.band
  rw [Band.right_one _ m.pos, Band.left_one _ m.pos]
  exact m.short

theorem Marker.profile_meter (m : Marker K.G) :
    (m.band.profile m.order).mass = K.d * m.mass := by
  rw [Band.mass_profile, max_eq_left m.order_pos.le, band, Band.mass_one,
    max_eq_left (sub_nonneg.mpr m.pos.le), Marker.mass, K.card_G]
  have : 0 < (K.d : ℝ) := Nat.cast_pos.mpr K.d_pos
  field_simp

end OAI.NumberTheory.Langlands.WeightMonodromy.Sight
