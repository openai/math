/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Torque.Relay.Led

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits

open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
set_option synthInstance.maxSize 4096

namespace Prism.Rotor

variable {S : NSA.Obj.{0}} {m : ℕˢ} (D : Rotor S m)

abbrev plug : Bit S := D.bit

@[internal] def tail (i : Bool) := D.plug.take i D.k

variable [HIdx S]

lemma warp_leg (i) :
    D.warp * (D.plug.leg i false * (D.encode * D.plug.leg false false)) =
    D.plug.leg i true * (D.encode * D.plug.leg false false) := by
  standardize
  simp only [← mul_assoc]
  exact D.rail.warp_identity _

end Prism.Rotor


lemma Archive.wire (z : Archive) {s} (a : z.main.Live s) :
    (z.helm s).Covers LoadsMat :=
  (z.cold_fueled a).toCovers

namespace Prism.Rotor

variable {z : Archive} (T : Torch z) {m : ℕˢ}
  (D : Rotor z.Spect m) (s : Slot)

def hook : (z.main.X s).Aut :=
  (T.yaw s (D.tail true))⁻¹ * ((z.helm s).shift D.page D.gap * T.yaw s (D.tail false))

def lift : (z.main.X s).Aut :=
  T.yaw s (-D.k) * D.pulse z s

lemma lift_sorted :
    (D.lift T s).move (D.sorted z s (natural _)) = D.gate T s := by
  exact mul_smul (T.yaw s (-D.k)) (D.pulse z s) (D.sorted z s _)

variable {s} (a : z.main.Live s)
include a

lemma through_leg (i j) (R : (z.main.X s).End) :
    (z.helm s).leg D.plug i j * ((D.lift T s).hom * R) =
      ((T.yaw s (D.tail j))⁻¹).hom *
        ((z.helm s).leg D.plug i j * ((D.pulse z s).hom * R)) := by
  have h : SemiconjBy ((z.helm s).leg D.plug i j) (T.yaw s D.k).hom
      (T.yaw s (D.tail j)).hom :=
    (T.rigged a).fits (D.plug.load_leg ..) (T.pivot_safe _) (T.pivot_safe _)
      ((D.plug.fits_send i j D.k).harmonic_pivot _)
  rw [lift,Iso.hom_mul,(T.trio a).yaw_neg,mul_assoc,← mul_assoc,(Board.semi_hom_inv h).eq,
    mul_assoc]

namespace Valid

variable {D} {t : ℝˢ} (h : D.Valid t) (w : D.Sized)
include h w

lemma hook_leg (i) :
    (D.hook T s).hom * ((z.helm s).leg D.plug i false *
      ((D.lift T s).hom * (z.helm s).leg D.plug false false)) =
    (z.helm s).leg D.plug i true *
      ((D.lift T s).hom * (z.helm s).leg D.plug false false) := by
  rw [D.through_leg T a, D.through_leg T a, ← mul_assoc, ← Iso.hom_mul,
    hook, mul_assoc,mul_inv_cancel_right,Iso.hom_mul,mul_assoc]
  congr 1
  have b := z.wire a
  have E : (D.pulse z s).hom = (z.helm s).seat D.encode := h.pulse w a
  have W : ((z.helm s).shift D.page D.gap).hom = (z.helm s).seat D.warp :=
    (z.cold_fueled a).shift_seat (h.ready w)
  have j := h.encode_load w
  have k := D.plug.load_leg
  rw [E,W]
  unfold Board.leg
  have r := j.mul (k false false)
  rw [← b.mul j (k false false), ← b.mul (k i false) r, ← b.mul (k i true) r,
    ← b.mul (show LoadsMat D.warp from (h.ready w).matrix) ((k i false).mul r),
    D.warp_leg]

lemma sling :
    (z.wire a).send D.plug ((D.lift T s).move ((z.helm s).band D.plug false).flag) =
      (D.hook T s).graph.flag :=
  (z.wire a).sling _ _ _ (h.hook_leg T a w)
