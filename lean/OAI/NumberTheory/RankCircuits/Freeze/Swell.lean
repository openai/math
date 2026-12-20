module

public import OAI.NumberTheory.RankCircuits.Freeze.Safe
public import OAI.NumberTheory.RankCircuits.HGridArray2

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Square

variable {z : Archive}
open EC


variable {E : Env}

def Keys.tor (j : Job E) (t : Pad j) : Dot E → Z :=
  fun i => (t i).val.up

@[internal] def padLift (t : KeysPad E) : Strings E :=
  ★[j := job E](Keys.tor j t)

@[internal] def padKey (t : KeysPad E) : Sensor E :=
  ★[j := job E](Keys.join j t 0)

@[internal] def pixelChip (t : KeysPad E) : Wave E :=
  chip (padKey t)

theorem padLift_zero : padLift (0 : KeysPad E) = 0 := by
  standardize; funext i; exact Pt.up_zero

theorem padKey_add (s t : KeysPad E) : padKey (s+t) = padKey s + padKey t := by
  standardize; funext i; cases i <;> simp [Keys.join]

theorem pixelChip_add (s t : KeysPad E) :
    pixelChip (s+t) = pixelChip s * pixelChip t := by
  rw [pixelChip,padKey_add,chip_add]; rfl

theorem Stringed.add {y t : Strings E} (hy : Stringed y) (ht : Stringed t) :
    Stringed (y+t) := by
  standardize with hy ht
  intro i
  rw [Pi.add_apply,map_add]
  exact add_mem (hy i) (ht i)

theorem padLift_stringed (t : KeysPad E) : Stringed (padLift t) := by
  standardize
  intro i
  unfold Keys.tor; rw [pr_up]; exact E.grid_level _ (t i).prop

theorem padLift_height (y : Strings E) (t : KeysPad E) (i) (c) :
    hvHeight E (resolve E c ((y + padLift t) i)) =
      hvHeight E (resolve E c (y i)) := by
  standardize
  rw [Pi.add_apply, Keys.tor, resolution, smul_add, map_add]
  exact E.height_add_tors _ (by
    rw [map_nsmul,pr_up]; exact (torsion_of_grid (t i).prop).nsmul)

theorem watch_mark_pad (l : Level) {c : ℕˢ} (hc : c ∣ masterN E) (j : ℤˢ) (t : KeysPad E) :
    Watch (ticket E l c j) (mark c (j • labels E l + padLift t)) := by
  rw [ticket_eq, mul_assoc]
  apply mark_watch _ _ (((labels_stringed l).zsmul _).add (padLift_stringed _)) _ (by trop)
  intro i
  rw [padLift_height,show (j • labels E l) i = j • labels E l i by standardize; rfl]
  exact (sub_le_iff_le_add.mp (abs_le.mp (labels_height_single E l hc i j)).2).trans_eq (by ring)

abbrev Spins (z : Archive) := z.Spect ⟶ᵢ KeysPad z.E

@[internal] def flashPad (t : Spins z) : Vibe z :=
  ★[j := job z.E](fun i => Keys.chip j (Keys.join j (t i) 0))

theorem flashPad_apply (t : Spins z) (i) : flashPad t i = pixelChip (t i) := by
  standardize; rfl

theorem flashPad_signal (t : Spins z) : Signal 0 (uniform (flashPad t)) :=
  signal_uniform fun i => by rw [flashPad_apply]; exact chip_watch _

theorem flashPad_safe (t : Spins z) : Safe (uniform (flashPad t)) :=
  (flashPad_signal t).safe (by trop)

theorem flashPad_add (t u : Spins z) : flashPad (t+u) = flashPad t * flashPad u := by
  apply arr_ext; intro i
  rw [flashPad_apply,NF.rows_mul,flashPad_apply,flashPad_apply, ←pixelChip_add]
  rw [show (t+u) i = t i + u i by standardize; rfl]

namespace Torch
variable (T : Torch z)

@[internal] def flagWith (k : Steps z) (t : Spins z) : Vibe z :=
  ★[j := job z.E, c := T.c, y := T.y](fun i =>
    Keys.mark j c (k i • y + Keys.tor j (t i)))

theorem flagWith_apply (k : Steps z) (t : Spins z) (i) :
    T.flagWith k t i = mark T.c (k i • T.y + padLift (t i)) := by
  standardize; rfl

theorem flagWith_signal {r} {k : Steps z} (h : ∀ i, T.stub (k i) ≤ r) (t : Spins z) :
    Signal r (uniform (T.flagWith k t)) :=
  signal_uniform fun i => by
    rw [flagWith_apply]; exact (watch_mark_pad _ T.c_dvd _ _).mono (h i)

theorem flagWith_safe {k : Steps z} (h : Tunable k) (t : Spins z) :
    Safe (uniform (T.flagWith k t)) :=
  T.flagWith_signal (T.stub_small h) t

theorem flagWith_zero (k : Steps z) : T.flagWith k 0 = T.flag k := by
  apply arr_ext; intro i
  rw [flagWith_apply,flag_apply, show (0 : Spins z) i = 0 by standardize; rfl,
    padLift_zero,add_zero]

end Torch
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
