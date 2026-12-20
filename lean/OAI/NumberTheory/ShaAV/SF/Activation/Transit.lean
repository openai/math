module

public import OAI.NumberTheory.ShaAV.SF.Activation.Recenter
import OAI.NumberTheory.ShaAV.SF.Activation.Bandwidth
import OAI.NumberTheory.ShaFiniteness.Activation.Perturb

/- Modified from ShaFiniteness.Activation.Transit; see also credits in ShaFiniteness. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Activation.SceneV

open OAI.NumberTheory.RankCircuits EC Jets ParamV Stage OAI.NumberTheory.HeckeWeil.AR

variable [TapeTheory] [FlagTheory.{1}]
variable {u : ParamV} {d : ActDataV u} (c : SceneV d)
variable (w : WorkshopV d (scale c.q))
variable (m : FinEmb d.K d.arena.p)

local notation "iris" => Board.Eye.iris (c.day m)
local notation "see" => Board.Eye.see (c.day m)

local notation "band₀" => Jets.band d.n (scale c.q)
local notation "low" => d.script.lift (Op.mask (lowRows w.probe band₀))
local notation "high" => d.script.lift (Op.mask (highRows w.probe band₀))

/-- In low rows V intertwines U and G at high precision. -/
def Transit (V U G : d.script.Bop) : Prop :=
  (low * (V * U - G * V)).DivAt m (10 * scale c.q * u.P)

private lemma split : see high + see low = 1 := by
  rw [← (c.day m).see_add (Script.valid_mask _) (Script.valid_mask _),
    show high + low = 1 from funext fun _ => high_low .., (c.day m).see_one]

variable {c w m} {V U G : d.script.Bop}
variable (v : (c.day m).Turn V) (a : (c.day m).Turn U)
  (b : (c.day m).Turn G) (h : c.Transit w m V U G)
include v a b h

private lemma error_rank :
    len (see V * see U - see G * see V).range ≤ scale c.q * u.P / u.L := by
  let Δ := see V * see U - see G * see V
  have van : see low * Δ = 0 := by
    have r := v.valid.mul a.valid
    have s := b.valid.mul v.valid
    unfold Δ
    rw [← (c.day m).see_mul v.valid a.valid, ← (c.day m).see_mul b.valid v.valid,
      ← (c.day m).see_sub r s, ← (c.day m).see_mul (Script.valid_mask _) (r.sub s)]
    exact (c.day m).see_eq_zero ((Script.valid_mask _).mul (r.sub s)) h
  have sub : Δ.range ≤ (see high).range := by
    have eq : Δ = see high * Δ := by
      calc
        _ = (see high + see low) * Δ := by rw [split, one_mul]
        _ = _ := by rw [add_mul, van, add_zero]
    rw [eq, ← Obj.Hom.map_top, Obj.Hom.mul_map]
    exact Obj.Hom.map_le_range ..
  have size : len (c.P.act high).range ≤ (actSlot c.q).width * (21 / u.L ^ 2) := by
    change len (c.P.vert (Op.mask _)).range ≤ _
    rw [c.full.rank_vert (Op.pure_mask _) (Op.rat_mask _), c.vol]
    exact mul_le_mul_of_nonneg_left w.high_rank (actSlot c.q).width_pos.le
  refine (len_mono sub).trans (((c.day m).len_range_le (Script.valid_mask _)).trans ?_)
  refine (mul_le_mul_of_nonneg_left size u.P_pos.le).trans ?_
  rw [actSlot_width]
  money

lemma Transit.dist_bound {x : F (c.day m).bar.Cut}
    (hx : InCap (-(2*C0) - r0) (2*C0) x) :
    dist (warp (see G) (warp (see V) x)) (warp (see V) (warp (see U) x)) ≤ c.mist := by
  rw [dist_comm, ← warp_mul v.bijective a.bijective, ← warp_mul b.bijective v.bijective]
  apply le_of_sq_le_sq _ (by money)
  refine (dist_sq_warp_le_rank (by money) hx
    (by exact v.bijective.comp a.bijective) (by exact b.bijective.comp v.bijective)).trans ?_
  refine (mul_le_mul_of_nonneg_left (error_rank v a b h) (by positivity)).trans ?_
  money

end OAI.NumberTheory.ShaFiniteness.Activation.SceneV
