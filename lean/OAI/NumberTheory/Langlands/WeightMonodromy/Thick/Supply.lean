module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Common
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.ParallelBase
import OAI.NumberTheory.Langlands.StageRegister

/-!
# Basic dawn stage supply

Given stock limit and positive-length loom row, provides dawn stages at every
positive scale for the canonical law of a given rate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thick

open scoped Dawn.Common
open EN Arrows Restr.Packet

variable {K P : GField}

theorem Layer.len_tile_pos [EmAtlasTheorem] [AtlasTheorem] [Win.RoomAPI]
    {r : Restr.Request K P} {L : Loom (weights P)} (A : Layer r L)
    (h : A.press.Law) {D} (hD : 0 < D) :
    0 < len L.ar.G (L.ar.gen (A.press.tile D)) := by
  change 0 < len A.press.R.G (A.press.R.gen (A.press.tile D))
  rw [Press.tile, (h.desk.digits ..).len_tile]
  exact mul_pos (Nat.cast_pos.mpr K.d_pos) (hD.trans_le (le_max_left ..))

theorem Stock.supply [Dawn.Common] [Sight.ParallelBase]
    (S : Stock P) {L} (m : S.Limit L) (X : plan.rows)
    (hX : 0 < len L.ar.G (L.ar.gen X))
    (Ω : Type) [Finite Ω] [Nonempty Ω] {ρ : ℝ} (hρ : 0 < ρ) (Λ : PosReal) :
    ∃ D : Dawn.Stage L.rooms X Ω, D.Valid Λ.val (.canonical Ω ρ) := by
  obtain ⟨p, _⟩ := S.lift m
  obtain ⟨T, ⟨r⟩⟩ := LMS.Stage.HaveRuler.exists_ruler p.S _
    (L.postScale_pos X Λ.property hX)
  obtain ⟨R⟩ := Sight.ParallelBase.recorder (T := T) p.L m.gen S.rate_gen r.gen
    (fun x hx => by rw [r.d, hx, mul_zero]) hρ
  let o := (T.builder (r.rect p.rect) (L.dest p X).grade (R.register Ω)).build
  exact ⟨_, L.valid_dawn p X r Λ.property hX o⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Thick
