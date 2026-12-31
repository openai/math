module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Cross
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Lane
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Nominal

/-!
# A cross regarded as a lane; qualified abbreviations.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Logic.Langlands.Pulse


namespace Cross

variable {M : Mission}

section

variable {L : Stage M} {b c : Band} (x : Cross L b c)

abbrev lane : Lane := ⟨.low,b,.high,c,x.d⟩

abbrev mag := x.lane.mag L.toMill

variable {A : Alphabet}

/-- Scaled specialization from low. -/
abbrev low (z : (L.slot .low b).Flag A) : x.Z.Flag A :=
  x.lane.specL L.toMill z

/-- Scaled specialization from high. -/
abbrev high (z : (L.slot .high c).Flag A) : x.Z.Flag A :=
  x.lane.specR L.toMill z

lemma low_run {B} (p : Port A B) (z : (L.slot .low b).Flag A) :
    x.low ((L.slot .low b).run p z) = x.Z.run p (x.low z) :=
  Lane.specL_run ..

lemma high_run {B} (p : Port A B) (z : (L.slot .high c).Flag A) :
    x.high ((L.slot .high c).run p z) = x.Z.run p (x.high z) :=
  Lane.specR_run ..

lemma mag_nonneg : 0 ≤ x.mag := Lane.mag_nonneg

lemma low_scale (z : (L.slot .low b).Flag A) {a : ℝ} (ha : 0 ≤ a) :
    x.low (z.scale a) = (x.low z).scale a := by
  change (x.left.flag _).scale x.mag = ((x.left.flag z).scale x.mag).scale a
  rw [Beam.flag_scale]
  simp only [← Score2.dilate_eq, dilate_dilate _ x.mag_nonneg ha,
    dilate_dilate _ ha x.mag_nonneg, mul_comm x.mag]

lemma high_scale (z : (L.slot .high c).Flag A) {a : ℝ} (ha : 0 ≤ a) :
    x.high (z.scale a) = (x.high z).scale a := by
  change (x.right.flag _).scale x.mag = ((x.right.flag z).scale x.mag).scale a
  rw [Beam.flag_scale]
  simp only [← Score2.dilate_eq, dilate_dilate _ x.mag_nonneg ha,
    dilate_dilate _ ha x.mag_nonneg, mul_comm x.mag]

lemma Live.scaled_sign_half {x : Cross L b c} (h : x.Live)
    (branch : x.Tile → Bool) (w : Bool → (L.slot .high c).Flag A) :
    pairing (x.low (L.F.signHalf _)) (x.mosaic.mix branch (fun k => x.high (w k))) = 0 := by
  change pairing ((x.left.flag _).scale x.mag)
    (x.mosaic.mix branch (fun k => (x.right.flag _).scale x.mag)) = 0
  rw [x.mosaic.mix_scale branch (fun k => x.right.flag (w k)),
    ← Score2.dilate_eq, ← Score2.dilate_eq]
  rw [pairing_dilate _ _ x.mag_nonneg, pairing_dilate_right _ _ x.mag_nonneg, h.sign_half]
  simp

end

section

variable [Scope] [Clock] {L : ∀ [Tick], Stage M} {b c : ∀ [Tick], Band}
  (x : ∀ [Tick], Cross L b c) {A : ∀ [Tick], Alphabet}

/-- Generic crossing, scaled. -/
abbrev Open := Leg L.toMill x.lane

/-- Full crossing. -/
abbrev Full := Ferry L.toMill x.lane

/-- Low side rich. -/
abbrev Out := Vast L.toMill x.lane

/-- High side rich. -/
abbrev Back := Vast L.toMill x.lane.flip

variable {x}

lemma Open.live (h : Open x) : Often x.Live := by
  pulse [h.works, Leg.on h] with w t
  exact ⟨w,t⟩

lemma Open.mag_le (h : Open x) : Often (x.mag ≤ 1) := by
  pulse [h.works,h.legal,h.b.good,h.c.good] with w e g k
  rw [mag, Lane.mag, Real.sqrt_le_one]
  exact (div_le_one (Lane.den_pos g k _)).mpr (e.area_le w g k)

lemma Full.opens (h : Full x) : Open x := h.leg

lemma Out.opens (h : Out x) : Open x := h.toLeg

lemma Back.opens (h : Back x) : Open x := h.toLeg.flip

lemma Open.gap_low (h : Open x)
    (z w : ∀ [Tick], (L.slot .low b).Flag A) :
    gap (x.low z) (x.low w) ≤ gap z w :=
  Leg.gap_specL h

lemma Open.gap_high (h : Open x)
    (z w : ∀ [Tick], (L.slot .high c).Flag A) :
    gap (x.high z) (x.high w) ≤ gap z w :=
  Leg.gap_specR h

lemma Open.low (h : Open x) {z : ∀ [Tick], (L.slot .low b).Flag A} (t : Tame z) :
    Tame (x.low z) :=
  h.tame_specL t

lemma Open.high (h : Open x) {z : ∀ [Tick], (L.slot .high c).Flag A} (t : Tame z) :
    Tame (x.high z) :=
  h.tame_specR t

end

end Cross

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
