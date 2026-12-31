module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Session.Fare
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Cross.Couple
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Cross.Portage
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Nominal
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.LaneOps

/-!
# Harmony of positive programs across one prime
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Logic.Langlands.Pulse Real Stage

namespace Session

open Analysis.Langlands


variable [Scope] [Clock] [Scene] [Receiver]
open Scene Receiver

omit [Receiver] in
private lemma absorb {u : ∀ [Tick], Lane}
    (v : Vast L.toMill u) (b : FieldOK u.b) {y : ∀ [Tick], ℝ}
    (h : Often (u.area L.toMill * y^2 ≤ u.area L.toMill * (K/cap)^2 + u.b.cost u.s K cap)) :
    Negligible base (glim (u.mag L.toMill * y)) := by
  have e : Often ((u.mag L.toMill * y)^2 ≤ (K/cap)^2 + u.b.cost u.s K cap / u.den L.toMill) := by
    pulse [v.works,v.b.good,v.c.good,v.legal,v.toLeg.den,h] with w b c g den h
    rw [mul_pow, Lane.mag_sq b c, div_mul_eq_mul_div, div_le_iff₀ den,
      add_mul,div_mul_cancel₀ _ den.ne',mul_comm ((K/cap)^2) _]
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_right (g.area_le w b c)
      (sq_nonneg _)) le_rfl)
  have z : Negligible fuel (glim (u.b.cost u.s K cap / u.den L.toMill)) := by
    have m := b.cost_cap u.s K
    unfold Price at m
    have pos : Often (0 < u.b.vol u.s) := b.good.imp fun h => h.vol_pos _
    pace [flush,rich,credit,m,pos,v.funds]
  pace [z,e,glim_cap,flush,rich,large,credit,between]

variable {b c : ∀ [Tick], Band} {x : ∀ [Tick], Cross L b c}

structure Amity (x : ∀ [Tick], Cross L b c)
    (a t : ∀ [Tick], Bool → Tone D) (f : ∀ [Tick], x.Tile → Bool) : Prop where
  low : FieldOK b
  high : FieldOK c
  reach : Often (x.InReach F)
  rich : Cross.Out x ∨ Cross.Back x
  a_calm (j : Bool) : Calm x.lane (a j)
  t_calm (j : Bool) : Calm x.lane.flip (t j)
  maps : Often (x.Match a t f)

namespace Amity
variable {a t : ∀ [Tick], Bool → Tone D} {f : ∀ [Tick], x.Tile → Bool}
  (h : Amity x a t f)
include h

lemma opens : Cross.Open x := h.rich.elim (fun v => v.opens) (fun v => v.opens)

lemma drift (r : ∀ [Tick], Bool) : Negligible base (glim (x.mag * x.echoDrift D r)) := by
  rcases h.rich with v | v
  · apply absorb v h.low
    pulse [sensor,cap_ok,v.legal,h.reach] with s c g p
    exact (s.echo r).matchesLens .low p.low p.high g.valid _ ⟨cap_ge,c⟩
  · have eq : glim (x.mag * x.echoDrift D r) = glim (x.lane.flip.mag L.toMill * x.echoDrift D r) := by
      exact glim_eq_iff.mpr (h.opens.legal.imp fun g => by
        simp only [Cross.mag, Lane.mag, g.den, Lane.area_flip])
    rw [eq]
    apply absorb v h.high
    pulse [v.works,sensor,cap_ok,v.legal,h.reach] with w s c' g p
    have same : dist
        ((x.lane.flip.left L.toMill).flag ((L.atBand .high c).flag (D.echo r)))
        ((x.lane.flip.right L.toMill).flag ((L.atBand .low b).flag (D.echo r))) =
        x.echoDrift D r :=
      (dist_comm ..).trans <| congrArg (fun l => dist
        (l.right.flag ((L.atBand .low b).flag (D.echo r)))
        (l.left.flag ((L.atBand .high c).flag (D.echo r))))
        (w.sound.lens_flip x.d (L.X .high c) (L.X .low b))
    rw [← same]
    exact (s.echo r).matchesLens .high p.high p.low g.valid _ ⟨cap_ge,c'⟩

end Amity

/-! ### Processing the sensor through a matched shot -/
section
variable {S : ∀ [Tick], Static} {X : ∀ [Tick], Screen S}
  {I : ∀ [Tick], Type} {A B : ∀ [Tick], Alphabet}
  (m : ∀ [Tick], Mosaic X I) (f : ∀ [Tick], I → Bool)
  (u v : ∀ [Tick], I → Port A B)

omit [Scene] [Receiver]

private lemma mix_small (z w : ∀ [Tick], Bool → X.Flag A) (c : ∀ [Tick], ℝ)
    (pos : Often (0 ≤ c)) {e : ∀ [Tick], ℝ} (g : Negligible base (glim e))
    (h : Often (c * dist (m.channels u (m.mix f z)) (m.channels v (m.mix f w)) ≤ e)) :
    Hazy (m.channels u (m.mix f fun j => (z j).scale c))
      (m.channels v (m.mix f fun j => (w j).scale c)) := by
  apply hazy_iff.mpr
  apply g.mono
  apply leO_of_abs_le
  pulse [pos,h] with p h
  rw [abs_of_nonneg dist_nonneg,Mosaic.mix_scale,Mosaic.mix_scale,
    Mosaic.channels_scale,Mosaic.channels_scale,
    ← Score2.dilate_eq, ← Score2.dilate_eq]
  exact (dist_dilate _ _ p).trans_le (h.trans (le_abs_self _))

private lemma mix_step (z w y : ∀ [Tick], Bool → X.Flag A)
    (h : ∀ j, Hazy (y j) (z j + w j)) :
    Hazy (m.channels u (m.mix f y))
      (m.channels u (m.mix f z) + m.channels u (m.mix f w)) :=
  (Mosaic.channels_hazy m u
    (Mosaic.mix_hazy m f (y := fun j => z j + w j) h)).trans
    (hazy_of_eq (.pure (by intro; rw [Mosaic.mix_add,Mosaic.channels_add])))

end

namespace Amity
variable {a t : ∀ [Tick], Bool → Tone D} {f : ∀ [Tick], x.Tile → Bool}
  (h : Amity x a t f)
  {B : ∀ [Tick], Alphabet}
  {u v : ∀ [Tick], x.Tile → Port D.carrier B}

include h

lemma transport (l : Often (x.Link K F u v)) (m : Node) :
    Hazy
      (x.mosaic.channels u (x.mosaic.mix f fun j => x.low ((a j).note .low b m)))
      (x.mosaic.channels v (x.mosaic.mix f fun j => x.high ((t j).note .high c m))) := by
  let left : ∀ [Tick], Node → Bool → x.Z.Flag D.carrier :=
    fun m j => x.left.flag ((a j).note .low b m)
  let right : ∀ [Tick], Node → Bool → x.Z.Flag D.carrier :=
    fun m j => x.right.flag ((t j).note .high c m)
  induction m using Node.steps with
  | code =>
    refine mix_small x.mosaic f u v (left .code) (right .code) x.mag
      (.pure x.mag_nonneg) sensor_err ?_
    pulse [h.opens.mag_le,h.opens.live,sensor,h.reach,h.maps,l] with g w s r m l
    exact (mul_le_of_le_one_left dist_nonneg g).trans (Cross.code_dist w s r m l)
  | reed d =>
    refine mix_small x.mosaic f u v (left (.reed d)) (right (.reed d)) x.mag
      (.pure x.mag_nonneg) (h.drift (a false).t) ?_
    pulse [h.maps,l] with m l
    exact mul_le_mul_of_nonneg_left (Cross.reed_dist m l d) x.mag_nonneg
  | after d before reed =>
    refine Hazy.trans ?_ ((before.plus reed).trans (Hazy.symm ?_))
    · refine mix_step _ _ _ _ _ _ fun j => ?_
      simp only [Tone.note_after]
      exact sort_left (h.a_calm j d)
    · refine mix_step _ _ _ _ _ _ fun j => ?_
      simp only [Tone.note_after]
      exact sort_right h.opens (h.t_calm j d)

lemma note (m : Node) :
    Hazy
      (x.mosaic.mix f fun j => x.low ((a j).note .low b m))
      (x.mosaic.mix f fun j => x.high ((t j).note .high c m)) := by
  let u : ∀ [Tick], x.Tile → Port D.carrier D.carrier := fun _ => pull (Equiv.refl _)
  exact (Mosaic.channels_gap x.mosaic u _ _).symm.trans
    (h.transport (.pure (x.link_refl K F u)) m)
end Amity

end Session

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
