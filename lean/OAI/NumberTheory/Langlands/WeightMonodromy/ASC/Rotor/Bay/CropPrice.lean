module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Bay.Crop
import OAI.NumberTheory.Langlands.SatArrow
import OAI.NumberTheory.Langlands.Sb.SbPairTensor

/-! Price agreement for the crescent phase on the cropped bundle. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Bay

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} [Ambient R] {G : Type} (V : Bay R G)

/-- Price from displayed scores. -/
def toll (Y : R.Bundle) (D : G → Score Y.Cut) (d : ℝ → ℝ) : EReal :=
  V.price Y (fun g t => (D g).ge t) d

variable {V} {b : Plate} (h : V.Spans b) (Y : R.Bundle)

namespace Spans

theorem d_crop (u : (h.crop.tensor Y).Cut) :
    (h.crop.tensor Y).d u =
      (V.tape.tensor Y).d (((V.zone b).incl ⊗ₐ aid Y.gen).push u) := by
  let f : Mor h.crop.obj V.tape.obj := (V.tape.sat (V.zone b)).incl
  have hf : f.SatMono := Sb.satMono_incl _ h.rat.isSat.2
  have e : (h.crop.tensor Y).map (V.tape.tensor Y) (f ⊗ₐ aid Y.obj) =
      (V.zone b).incl ⊗ₐ aid Y.gen := by
    rw [Bundle.map_tensor, Bundle.map_aid, show h.crop.map V.tape f = _ from h.rat.subbundle_map]
  rw [← e, Bundle.d_push_sat]
  exact hf.whiskerRight Y.obj

theorem price_crop (D : G → Score Y.Cut) (κ t : ℝ) (ok : b.OK) :
    V.toll Y D (rise b κ t) =
      -(h.crop.tensor Y).d (crescent (Sb.pair _ _) (h.step κ) D t) := by
  unfold toll price
  rw [d_crop]
  congr 2
  unfold coil crescent IndepPair.wound
  simp_rw [((V.zone b).incl ⊗ₐ aid Y.gen).gc.l_iSup]
  refine iSup_congr fun g => iSup_congr fun s => ?_
  rw [Sb.rect_eq_tensor, Sb.rect_eq_tensor, Sb.push_tensor, step, h.band_eq _ (rise_mem ok ..),
    Mor.aid_push]
  simp [rise]

end Spans

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Bay
