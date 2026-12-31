module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Session.Cover
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Hop
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.FlagGhost

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Extract
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Silence

/-!
# Monitor transfer through an audited auxiliary lane
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Logic.Langlands.Pulse Real Stage

namespace Session


variable [Scope] [Clock] [Scene] [Site] [Receiver] [Roster]
open Scene Site Receiver Roster

omit [Scope] [Clock] [Scene] [Site] [Receiver] [Roster] in
private lemma mix_adjoin {S : Static} {Z : Screen S} {I : Type} {A B : Alphabet}
    (m : Mosaic Z I) (f : I → Bool) (x : Bool → Z.Flag A) (w : S.Flag B) :
    m.mix f (fun j => Z.adjoin (x j) w) = Z.adjoin (m.mix f x) w := by
  unfold Screen.adjoin
  rw [Mosaic.mix_add, Mosaic.mix_run, Mosaic.mix_const]

namespace Amity

open Analysis.Langlands

section
omit [Scene] [Site] [Receiver] [Roster]
variable {k : ∀ [Tick], ℕ} [∀ [Tick], NeZero k]
  {A : ∀ [Tick], Alphabet} {S : ∀ [Tick], Static} {Z : ∀ [Tick], Screen S}

private lemma descent (g : ∀ [Tick], Fin k → Perm A)
    (z w : ∀ [Tick], Fin (k+1) → Z.Flag A)
    (m : Moderate base (glim ↑k)) (start : Hazy (z 0) (w 0))
    (stepZ : ∀ i : ∀ [Tick], Fin k,
      Hazy (z i.succ) (cmid (z i.castSucc) (rename (g i) (z i.castSucc))))
    (stepW : ∀ i : ∀ [Tick], Fin k,
      Hazy (w i.succ) (cmid (w i.castSucc) (rename (g i) (w i.castSucc))))
    (j : ∀ [Tick], Fin (k+1)) : Hazy (z j) (w j) := by
  refine le_antisymm (le_trans ?_ start.le) (gap_nonneg ..)
  refine ink_descent (fun i => dist (z i) (w i)) m (fun i => ?_) j
  refine le_trans ((stepZ i).gsubst₂ (stepW i)).le (ink_le ?_)
  pulse
  exact (dist_cmid ..).trans (by rw [dist_rename, add_self_div_two])

private lemma mix_step {I : ∀ [Tick], Type} (m : ∀ [Tick], Mosaic Z I)
    (f : ∀ [Tick], I → Bool) (g : ∀ [Tick], Perm A)
    (z w : ∀ [Tick], Bool → Z.Flag A)
    (h : ∀ j, Hazy (z j) (cmid (w j) (rename g (w j)))) :
    Hazy (m.mix f z) (cmid (m.mix f w) (rename g (m.mix f w))) := by
  refine (Mosaic.mix_hazy m f (y := fun j => cmid (w j) (rename g (w j))) h).trans ?_
  apply hazy_of_eq
  pulse
  simp only [cmid,rename,Mosaic.mix_scale,Mosaic.mix_add,Mosaic.mix_run]

end

section
variable {b c : ∀ [Tick], Band} {x : ∀ [Tick], Cross L b c}
  {a : ∀ [Tick], Tone D} {t : ∀ [Tick], Bool → Tone D} {f : ∀ [Tick], x.Tile → Bool}
  (h : Amity x (fun _ => a) t f)
include h

omit [Roster] [Site] in
lemma send_note (m : Node) :
    Hazy (x.low (a.note .low b m)) (x.mosaic.mix f fun j => x.high ((t j).note .high c m)) := by
  refine Hazy.trans ?_ (h.note m)
  apply hazy_of_eq
  pulse
  rw [Mosaic.mix_const]

lemma send_pad :
    Hazy (x.low (P.pad a .low b)) (x.mosaic.mix f fun j => x.high (P.pad (t j) .high c)) := by
  simp only [Panel.pad,Panel.bar,Cross.low_run,Cross.high_run,Mosaic.mix_run]
  exact (h.send_note .whole).run P.port

private lemma first :
    Hazy (x.low (P.monitor a .low b 0)) (x.mosaic.mix f fun j => x.high (P.monitor (t j) .high c 0)) := by
  refine Eq.trans ?_ h.send_pad
  apply ink_congr
  pulse
  simp only [Panel.monitor_zero, Cross.low, Cross.high, Lane.specL, Lane.specR,
    Beam.flag_adjoin, ← Screen.adjoin_scale, mix_adjoin, Screen.dist_adjoin_left]

lemma send_monitor (low : Audit x.lane a) (high : ∀ j, Audit x.lane.flip (t j))
    (q : ∀ [Tick], Fin (P.count+1)) :
    Hazy (x.low (P.monitor a .low b q)) (x.mosaic.mix f fun j => x.high (P.monitor (t j) .high c q)) := by
  have rp : 0 ≤ (glim (1/2) : HR) := by pace []
  have rm : Moderate base (glim (1/2)) := by pace []
  refine descent P.gate (fun i => x.low (P.monitor a .low b i))
    (fun i => x.mosaic.mix f fun j => x.high (P.monitor (t j) .high c i))
    count_mod h.first (fun i => ?_) (fun i => ?_) q
  · simp only [Panel.monitor_step, cmid, Cross.low_scale _ _ (by norm_num : (0:ℝ) ≤ 1/2)]
    apply Hazy.scale _ rp rm
    simp only [rename, ← Cross.low_run]
    exact sort_left (low i)
  · refine mix_step _ _ _ _ _ fun j => ?_
    simp only [Panel.monitor_step, cmid, Cross.high_scale _ _ (by norm_num : (0:ℝ) ≤ 1/2)]
    apply Hazy.scale _ rp rm
    simp only [rename, ← Cross.high_run]
    exact sort_right h.opens (high j i)

end

end Amity

variable (i : ∀ [Tick], Row)

lemma flat : Flat P (lo i) where
  note a m := by
    obtain ⟨p,t,f,s,h,-⟩ := audition i a
    exact (s.full ..).detached (fund_note (lo_ok i) .low a m).mild
      (((world.valid.and sensor).and (lo_ok i).fits).imp fun ⟨⟨w,k⟩,b⟩ =>
        a.centered .low w.sound.toSlotLaw k b _)
      f (fun j => (t j).note .high (hi .aux i) m) (h.send_note m)
  monitor q := by
    obtain ⟨p,t,f,s,h,g⟩ := audition i (.bass D)
    exact (s.full ..).detached (fund_monitor (lo_ok i) .low (.bass D) q).mild
      (((world.valid.and sensor).and (lo_ok i).fits).imp fun ⟨⟨w,k⟩,b⟩ =>
        P.centered_monitor _ .low w.sound.toSlotLaw w.climate k b _)
      f (fun j => P.monitor (t j) .high (hi .aux i) q)
      (h.send_monitor g (fun j => s.route.audit _ _) q)

lemma ready : Panel.Ready P (lo i) K F where
  kit := world.valid.imp fun w => ⟨w.sound.toSlotLaw,w.climate⟩
  sensor := sensor.imp fun g => ⟨_,_,g⟩
  band := (lo_ok i).fits
  sized := sized_P
  small := ink_eq_zero.mpr sensor_err
  flat := flat i

end Session

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
