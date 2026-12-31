module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesDiamond
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Cropping to a physical fee
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass


open scoped Ac
open Depths

variable {C : Ac} [Abel C] [TauDepth C] {X : C}

def dunk (s : ℝ) (x : Sb X) := (tau s _).push x

def crop (s : ℝ) (x : Sb X) := x ⊓ K s _

lemma dunk_le (s) (x : Sb X) : dunk s x ≤ x := by
  rw [dunk, ← x.range_incl, ← Mor.range_seq, ← tau_nat]
  exact Mor.range_seq_le ..

lemma dunk_mono (s) : Monotone (dunk (X := X) s) := fun _ _ h => Mor.push_mono _ h

lemma crop_le (s) (x : Sb X) : crop s x ≤ x := inf_le_left

lemma crop_mono (s) : Monotone (crop (X := X) s) := fun _ _ h => inf_le_inf_right _ h

lemma crop_killed (s) (x : Sb X) : Killed s (crop s x).obj :=
  killed_cut_iff.mpr inf_le_right

variable {s t : ℝ}

lemma crop_same {x : Sb X} (hx : Killed s x.obj) : crop s x = x :=
  inf_eq_left.mpr (killed_cut_iff.mp hx)

lemma dunk_add (hs : 0 ≤ s) (ht : 0 ≤ t) (x : Sb X) :
    dunk s (dunk t x) = dunk (t+s) x := by rw [dunk, dunk, dunk, tau_add ht hs, Mor.seq_push]

lemma dunk_crop (hs : 0 ≤ s) (ht : 0 ≤ t) (x : Sb X) :
    dunk t (crop (s+t) x) = crop s (dunk t x) := by
  rw [dunk, crop, ← tau_ker, add_comm, tau_add ht hs, Mor.ker_seq,
    Mor.push_inf_pull, tau_ker]
  rfl

lemma crop_sup (x y : Sb X) (hx : Killed s x.obj) : crop s (x ⊔ y) = x ⊔ crop s y :=
  (sup_inf_assoc_of_le y (killed_cut_iff.mp hx))

variable [Measured C]

lemma crop_rk (s : ℝ) (x : Sb X) :
    rk (crop s x) = rk x - rk (dunk s x) := by
  rw [crop, ← tau_ker, eq_sub_iff_add_eq, add_comm]
  exact (len C).sb_push_add ..

lemma crop_gap (s) (x y : Sb X) : gap (crop s x) (crop s y) ≤ gap x y :=
  (show gap (crop s x) (crop s y) = gap (crop s x) y by
    unfold gap crop; rw [inf_comm y (K ..), ← inf_assoc, inf_assoc x, inf_idem]).le.trans
      (gap_mono_left (crop_le ..) y)

lemma dunk_gap (s) (x y : Sb X) : gap (dunk s x) (dunk s y) ≤ gap x y := Mor.gap_push ..

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
