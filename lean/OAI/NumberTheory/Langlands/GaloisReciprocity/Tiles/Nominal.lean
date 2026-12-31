module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Relay
import OAI.NumberTheory.Langlands.GaloisReciprocity.Transmission
import OAI.NumberTheory.Langlands.GaloisReciprocity.ShotOps

/-!
# Specializations at nominal weight

These maps remain controlled even at tiny actual overlap.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
open Logic.Langlands.Pulse

namespace Lane
variable {L : Mill} {u : Lane} {A : Alphabet}

lemma mag_nonneg : 0 ≤ u.mag L := Real.sqrt_nonneg _

@[simp] lemma specL_zero : u.specL L (A := A) 0 = 0 := by
  simp [specL]

lemma specL_run {B : Alphabet} (p : Port A B) (x : (L.slot u.s u.b).Flag A) :
    u.specL L ((L.slot u.s u.b).run p x) = (u.Z L).run p (u.specL L x) := by
  rw [specL,specL,Beam.flag_run,Rack.run_scale]


@[simp] lemma specR_zero : u.specR L (A := A) 0 = 0 := by
  simp [specR]

lemma specR_run {B : Alphabet} (p : Port A B) (x : (L.slot u.t u.c).Flag A) :
    u.specR L ((L.slot u.t u.c).run p x) = (u.Z L).run p (u.specR L x) := by
  rw [specR,specR,Beam.flag_run,Rack.run_scale]

variable (hw : L.Works) (gb : u.b.Good) (gc : u.c.Good)
include gb gc

lemma mag_sq (L : Mill) : u.mag L ^ 2 = u.area L / u.den L :=
  Real.sq_sqrt (div_nonneg (Shot.area_nonneg ..) (den_pos gb gc L).le)

lemma dist_mag_sq (x y : (u.Z L).Flag A) :
    dist (x.scale (u.mag L)) (y.scale (u.mag L)) ^ 2 =
    u.area L / u.den L * dist x y ^ 2 := by
  rw [← Score2.dilate_eq,← Score2.dilate_eq,dist_dilate _ _ mag_nonneg,
    mul_pow,mag_sq gb gc]

lemma pairing_mag (x y : (u.Z L).Flag A) :
    pairing (x.scale (u.mag L)) (y.scale (u.mag L)) =
    u.area L / u.den L * pairing x y := by
  rw [← Score2.dilate_eq,← Score2.dilate_eq,pairing_dilate _ _ mag_nonneg,
    pairing_comm,pairing_dilate _ _ mag_nonneg,pairing_comm,
    ← mul_assoc,← pow_two,mag_sq gb gc]

lemma spec_pairing (x : (L.slot u.s u.b).Flag A) (y : (L.slot u.t u.c).Flag A) :
    pairing (u.specL L x) (u.specR L y) =
    u.area L / u.den L * hit u.d x y :=
  pairing_mag gb gc _ _

include hw

lemma Legal.dist_specL (h : u.Legal L) (x y : (L.slot u.s u.b).Flag A) :
    dist (u.specL L x) (u.specL L y) ≤ dist x y := by
  apply le_of_sq_le_sq _ dist_nonneg
  rw [specL,specL,dist_mag_sq gb gc]
  simpa only [Fintype.sum_unique,one_mul] using (h.thin hw gb gc).dist_sq_le x y


lemma Legal.dist_specR (h : u.Legal L) (x y : (L.slot u.t u.c).Flag A) :
    dist (u.specR L x) (u.specR L y) ≤ dist x y := by
  apply le_of_sq_le_sq _ dist_nonneg
  rw [specR,specR,dist_mag_sq gb gc]
  simpa only [Fintype.sum_unique,one_mul] using (h.thin_right hw gb gc).dist_sq_le x y

end Lane

variable [Scope] [Clock] {L : ∀ [Tick], Mill} {u : ∀ [Tick], Lane}
  {A : ∀ [Tick], Alphabet}

namespace Leg
variable (h : Leg L u)
include h

lemma den : Often (0 < u.den L) := by
  pulse [h.b.good,h.c.good] with g g'
  exact Lane.den_pos g g' L

lemma on : Often (u.d.On (u.X L) (u.Y L)) := by
  pulse [h.legal,h.b.good,h.c.good] with a g g'
  exact a.on g g'

lemma flip : Leg L u.flip :=
  ⟨h.works,h.c,h.b,by pulse [h.legal] with a; exact a.flip⟩

lemma spec_dot (x : ∀ [Tick], (L.slot u.s u.b).Flag A) (y : ∀ [Tick], (L.slot u.t u.c).Flag A) :
    dot (u.specL L x) (u.specR L y) = ink (u.area L / u.den L * hit u.d x y) := by
  apply ink_congr; pulse [h.b.good,h.c.good] with g g'
  exact Lane.spec_pairing g g' x y

section
variable {x y : ∀ [Tick], (L.slot u.s u.b).Flag A}

lemma gap_specL : gap (u.specL L x) (u.specL L y) ≤ gap x y := by
  apply ink_le; pulse [h.legal,h.works,h.b.good,h.c.good] with a w g g'
  exact a.dist_specL w g g' _ _

lemma hazy_specL (e : Hazy x y) : Hazy (u.specL L x) (u.specL L y) :=
  le_antisymm (h.gap_specL.trans_eq e) (gap_nonneg ..)

lemma tame_specL (hx : Tame x) : Tame (u.specL L x) := by
  have e := h.gap_specL (x := x) (y := 0)
  simp only [Lane.specL_zero] at e
  apply hx.self.of_abs_le
  rwa [abs_of_nonneg (gap_nonneg ..),abs_of_nonneg (gap_nonneg ..)]

end

section
variable {x y : ∀ [Tick], (L.slot u.t u.c).Flag A}

lemma gap_specR : gap (u.specR L x) (u.specR L y) ≤ gap x y := by
  apply ink_le; pulse [h.legal,h.works,h.b.good,h.c.good] with a w g g'
  exact a.dist_specR w g g' _ _

lemma hazy_specR (e : Hazy x y) : Hazy (u.specR L x) (u.specR L y) :=
  le_antisymm (h.gap_specR.trans_eq e) (gap_nonneg ..)

lemma tame_specR (hx : Tame x) : Tame (u.specR L x) := by
  have e := h.gap_specR (x := x) (y := 0)
  simp only [Lane.specR_zero] at e
  apply hx.self.of_abs_le
  rwa [abs_of_nonneg (gap_nonneg ..),abs_of_nonneg (gap_nonneg ..)]

end

end Leg

namespace Ferry

open Analysis.Langlands

variable (h : Ferry L u)
include h

lemma leg : Leg L u :=
  ⟨h.works,h.b,h.c,by pulse [h.aligned] with a; exact a.toLegal⟩

lemma haze_mag {x : ∀ [Tick], (u.Z L).Flag A} (hx : Tame x) :
    Hazy (x.scale (u.mag L)) x := by
  have n := (between.subpower.moderate.of_negligible h.ratio).mul_moderate
    (tame_iff.mp hx)
  refine hazy_iff.mpr (n.mono (leO_of_abs_le ?_))
  pulse [h.b.good,h.c.good] with g g'
  rw [abs_of_nonneg dist_nonneg,abs_mul,abs_of_nonneg dist_nonneg,
    ← Score2.dilate_eq,dist_dilate_self _ Lane.mag_nonneg,
    ← Lane.mag_sq g g',show u.mag L ^ 2 - 1 = (u.mag L + 1) * (u.mag L - 1) by ring,abs_mul]
  refine mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (abs_nonneg _) ?_) dist_nonneg
  exact (le_add_of_nonneg_left Lane.mag_nonneg).trans (le_abs_self _)

lemma haze_specL {x : ∀ [Tick], (L.slot u.s u.b).Flag A} (hx : Tame x) :
    Hazy (u.specL L x) ((u.left L).flag x) :=
  h.haze_mag (h.passLeft.tame hx)

lemma haze_specR {x : ∀ [Tick], (L.slot u.t u.c).Flag A} (hx : Tame x) :
    Hazy (u.specR L x) ((u.right L).flag x) :=
  h.haze_mag (h.passRight.tame hx)

end Ferry
end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
