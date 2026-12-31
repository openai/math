module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Hear
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Session.Runner
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.FlagGhost
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Nominal

/-!
# Gate comparison for a chord and mute transmission
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Logic.Langlands.Pulse Real Stage

namespace Session

open Analysis.Langlands


variable [Scope] [Clock] [Scene] [Site] [Receiver] [Roster] [Packet] [CastMembers]
open Scene Site Receiver Roster Packet CastMembers

variable {b c : ∀ [Tick], Band} {x : ∀ [Tick], Cross L b c}

lemma start_gate (i : ∀ [Tick], Segment) (o : Cross.Open x) :
    Hazy ((scan i c).turnLens x (x.low (A.start b))) (x.low (A.plain b)) := by
  apply hazy_iff.mpr
  apply sensor_err.mono
  apply leO_of_abs_le
  pulse [o.live,o.mag_le,awake,disk] with l m w d
  rw [abs_of_nonneg dist_nonneg]
  unfold Arena.Scan.turnLens Cross.low Lane.specL
  rw [Mosaic.channels_scale,← Score2.dilate_eq,← Score2.dilate_eq,
    dist_dilate _ _ x.mag_nonneg]
  exact (mul_le_of_le_one_left dist_nonneg m).trans
    (((scan i c).turn_start l w d).trans (le_abs_self _))

lemma fix_gate (i : ∀ [Tick], Segment) (o : Cross.Open x)
    (v : ∀ [Tick], Segment) (j : ∀ [Tick], stride) :
    Often ((scan i c).turnLens x (x.low (A.click b v j)) = x.low (A.click b v j)) := by
  pulse [o.live,awake] with l w
  unfold Arena.Scan.turnLens Cross.low Lane.specL
  rw [Mosaic.channels_scale]
  exact congrArg (fun y => Score2.scale y x.mag) ((scan i c).turn_click l w v j)

omit [Scope] [Clock] [Scene] [Site] [Receiver] [Roster] [Packet] [CastMembers] in
private lemma swap_scale {R : Rack} {B : Alphabet}
    (z : R.Flag B) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (z.scale r).scale s = (z.scale s).scale r := by
  simp only [← Score2.dilate_eq, dilate_dilate _ hr hs,
    dilate_dilate _ hs hr, mul_comm r]

namespace Amity

variable {a : ∀ [Tick], Bool → Tone D} {f : ∀ [Tick], x.Tile → Bool}
  (h : Amity x a (fun _ => .treble D) f)
  (r : Route x.p)
  {i : ∀ [Tick], Segment} {d : ∀ [Tick], Digit i}

include h r

lemma gate (heard : Heard i x.p d) (j : ∀ [Tick], stride) :
    Hazy ((scan i c).turnLens x (x.high (pass c i j)))
      (x.mosaic.mix f (fun l => x.low (A.lift b d (a l) j))) := by
  have n : Often ((scan i c).Near x F d) := heard.near r h.low h.high
  have link := (n.and sized_P).imp fun ⟨g,s⟩ =>
    (scan i c).lift_link K d (s.divides (packet.pick i)) g j
  refine Hazy.trans ?_ (((h.transport link .whole).scale gain_word g_mod).symm.trans ?_)
  · apply hazy_of_eq
    pulse [h.opens.live] with l
    rw [Mosaic.mix_const]
    unfold Cross.high Lane.specR Arena.Scan.turnLens
    rw [Mosaic.channels_scale,Mosaic.channels_scale,swap_scale _ x.mag_nonneg
      (show 0 ≤ A.gain from Nat.cast_nonneg _)]
    exact congrArg (fun z => Score2.scale z x.mag) ((scan i c).turn_scan l j)
  · apply hazy_of_eq
    pulse
    simp only [Arena.lift,Cross.low_scale _ _ (show 0 ≤ A.gain from Nat.cast_nonneg _),
      Cross.low_run,Mosaic.mix_scale,Mosaic.mix_run,Mosaic.channels_const]

lemma mute (heard : Heard i x.p 0) (j : ∀ [Tick], stride) :
    0 ≤ dot (x.low (A.start b)) (x.high (pass c i j)) := by
  have hh := h.opens.high (fund_pass h.high i j).tame
  have hh' := Mosaic.channels_tame x.mosaic ((scan i c).wires x) hh
  have ll := h.opens.low (fund_plain h.low).tame
  refine le_trans ?_ (Mosaic.channels_dot x.mosaic ((scan i c).wires x) _ _).le
  refine le_trans ?_ ((start_gate i h.opens).gsubst_dot hh').ge
  rw [dot_comm]
  refine le_trans ?_ ((h.gate r heard j).gsubst_dot ll).ge
  apply ink_nonneg
  pulse [h.opens.live,sensor,h.low.fits] with l s g
  unfold Cross.low Lane.specL
  rw [Mosaic.mix_scale,← Score2.dilate_eq, ← Score2.dilate_eq,
    pairing_dilate _ _ x.mag_nonneg, pairing_dilate_right _ _ x.mag_nonneg]
  refine mul_nonneg x.mag_nonneg (mul_nonneg x.mag_nonneg ?_)
  exact A.blind_nonneg l s g (Nat.cast_nonneg _) a f j

end Amity

lemma pool_test (r s : ∀ [Tick], Row) (i : ∀ [Tick], Segment) (j : ∀ [Tick], stride) :
    0 ≤ ink (pool atlas (A.start (lo r)) (pass (hi .main s) i j)) := by
  refine Cross.broadcast world.works ((lo_ok r).bench _) ((hi_ok .main s).bench _)
    (width .main r s) (fast .main r s)
    (fund_start (lo_ok _)).tame (fund_pass (hi_ok ..) i j).tame
    (avoid_null.union (sta i).light) ?_
  intro x hx g
  have c : Clear x.p := g.imp fun n m => n (Finset.mem_union.mpr (.inl m))
  have e := Route.mute i hx (g.imp fun n m => n (Finset.mem_union.mpr (.inr m)))
  obtain ⟨a,f,h,-⟩ := c.match r s hx
  exact h.mute hx e j

end Session

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
