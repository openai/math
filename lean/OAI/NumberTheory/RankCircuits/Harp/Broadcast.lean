/- Changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Resonate

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open Square NSA Growth Igneous Tally
set_option synthInstance.maxSize 4096

namespace Archive

open Arena Dynamo Harp
variable (z : Archive) [z.Ukulele]

open ScaleSeq

/-- Same sharp instrument, new bandwidth. -/
abbrev volume (s : Score z.E) (b : ℝˢ) := z.harp.band (topAudible b) s

@[legal] theorem legal_volume : Legal z.volume := by unfold volume; legal

theorem mute_volume (s b) : Loss.Mute z.sounds (z.volume s b) := z.mute_band _ _

@[trop_unfold] def Thin (b : ℝˢ) : Prop := 0 ≤ b ∧ gS.Tiny b

/-- Broadcast: new bandwidth not too much finer, same cost at present optimizer. -/
def Broadcast (s : Score z.E) : Prop :=
  ∀ ⦃b b'⦄, Thin b → Thin b' → b ≼ₐ[gS.v] b' + (master z.E)⁻¹ ^ 2 →
    ∀ {Z}, z.Venue gS Z →
      ∀ {L}, Loss.Exposed gS z.sounds (z.volume s b) L → ∀ w,
        z.volume s b' (L.prox w Z) =ₐ[gS.v] z.volume s b (L.prox w Z)

theorem broadcast_zero : z.Broadcast 0 := by
  intro b b' _ _ _ _ _ _ _ _
  simp only [volume,Instrument.band_zero]
  rtrop

theorem broadcast_pen (r) : z.Broadcast (pen z.E r) := by
  intro b b' _ _ _ _ _ _ _ _
  simp only [volume,Instrument.band_pen]
  rtrop

variable {z} {s t : Score z.E}

namespace Broadcast

theorem add (f : z.Broadcast s) (g : z.Broadcast t) : z.Broadcast (s+t) := by
  intro b b' p q h Z v L e w
  have eq (a) : z.volume (s+t) a = z.volume s a + z.volume t a := z.harp.band_add _ _ _
  rw [eq] at e
  rw [eq,eq,Loss.add_apply,Loss.add_apply]
  have m := z.mute_volume s b
  have n := z.mute_volume t b
  xrtrop only [f p q h v ((m.inl n).exposed.trans e) w,
    g p q h v ((m.inr n).exposed.trans e) w]

theorem scale (f : z.Broadcast s) {a m}
    (fat : Loss.Fat gS (topS.res a)) : z.Broadcast (s.scale a m) := by
  intro b b' p q h Z v L e w
  have eq (d) : z.volume (s.scale a m) d = topS.res a • z.volume s d :=
    z.harp.band_scale _ a s m
  rw [eq] at e
  rw [eq,eq,Loss.smul_apply,Loss.smul_apply]
  xrtrop only [fat,f p q h v (((z.mute_volume s b).into_scale fat).trans e) w]

theorem sum {I : NSA.Obj.{0}} [gS.Small I] {s : I → Score z.E} {l}
    (f : ∀ i, z.Broadcast (s i)) :
    z.Broadcast (Score.sum s l) := by
  have : topS.Small I := Scale.Small.mono (G:=gS) inferInstance (by trop)
  intro b b' p q h Z v L e w
  have eq (a) : z.volume (Score.sum s l) a = Loss.rsum (fun i => z.volume (s i) a) :=
    z.harp.band_sum _ s l
  rw [eq] at e
  rw [eq,eq,Loss.rsum_apply (by legal),Loss.rsum_apply (by legal)]
  vfocus_sum
  intro i
  exact f i p q h v
    ((Loss.part_rsum (fun j => z.mute_volume (s j) b) (by legal) i).exposed.trans e) w

end Broadcast

end Archive
end OAI.NumberTheory.RankCircuits
