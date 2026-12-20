module

public import OAI.NumberTheory.RankCircuits.Freeze.Glowstick

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square Arena
open scoped Surf

variable {E : Env}
variable {g : Scale} {A : Arena g} {V : A.Obj}

private theorem gate_pad (j : Job E) (t : Grid j.d) :
    ∃ a, ∀ x, j.gate 1 t.val.up x = j.bow x t * a := by
  obtain ⟨a,_,h⟩ := j.gate_torsion (y := 0) (by simp) t t.val.up (pr_up _)
  simp only [zero_add,Job.gate_zero,mul_one] at h
  exact ⟨a,fun x => (h x).trans (mul_comm ..)⟩

theorem pad_foam (t : KeysPad E) :
    ∃ a, mark 1 (padLift t) = pixelChip t * foam a := by
  standardize
  choose a h using fun i => gate_pad _ (t i)
  refine ⟨∏ i, a i, funext fun p => ?_⟩
  simp only [Keys.mark,Keys.tor,h,Finset.prod_mul_distrib,Pi.mul_apply,Keys.chip,Keys.tone_join]
  simp

theorem Batten.pad {c} {y : Strings E} (h : Batten c y) (t : KeysPad E) :
    Batten c (y + padLift t) := by
  refine ⟨h.1.add (padLift_stringed _),fun i => ?_⟩
  rw [padLift_height]; exact h.2 i

theorem Batten.zero (c) : Batten c (0 : Strings E) := by
  have n : 0 ≤ allot := by trop
  standardize with n; simp [resolution,n]

theorem batten_pad (c) (t : KeysPad E) : Batten c (padLift t) := by
  simpa only [zero_add] using (Batten.zero c).pad t

theorem pixelChip_buoy (t : KeysPad E) : Buoy (pixelChip t) := .watch (chip_watch _) (by trop)

variable {z : Archive}
open Torch

namespace Reef.Banked

variable {R : Reef z.E V} {T : Torch z} {X : V.Pt}

theorem at_pad (h : R.Banked T X) (t : KeysPad z.E) :
    (R.spray X (mark T.c (padLift t)) (pixelChip t)).val ≺ drip := by
  let u := mark T.c (padLift t)
  let v := mark 1 (padLift t)
  let w := pixelChip t
  obtain ⟨r,tr,p⟩ := h.standard
  have a : (R.spray X v u).val ≺ drip := by
    have b := h.climb_small (a := 1) (by standardize; exact one_dvd _) T.c_dvd
      (by rw [T.heat_c]; trop) (padLift t) (fun r _ _ => batten_pad r t)
    rw [T.heat_c] at b
    unfold v u; trop
  rw [R.spray_comm _ v u] at a
  have b : R.spray X v w ≤ r :=
    R.spray_le_of_scalar X p.1 (batten_pad _ t).mark_buoy (pixelChip_buoy _) (pad_foam _)
  change (R.spray X u w).val ≺ drip
  rtrop [R.spray_nonneg X u w,R.triangle X u v w,h.1]

theorem badge_pad (h : R.Banked T X) {j} (s : Jet j) (t : KeysPad z.E) :
    (R.spray X (T.badgeWith j t) (T.badge j * pixelChip t)).val ≺ drip := by
  let v := T.badge j * mark T.c (padLift t)
  have m := T.high.batten s
  have a : (R.spray X v (T.badgeWith j t)).val ≺ drip :=
    h.jitter m (batten_pad _ _) (m.pad t)
  rw [R.spray_comm] at a
  have b : (R.spray X v (T.badge j * pixelChip t)).val ≺ drip := by
    rw [R.cancel]
    · exact h.at_pad _
    · exact m.mark_buoy
    · exact (batten_pad _ _).mark_buoy
    · exact pixelChip_buoy _
  rtrop [R.spray_nonneg X (T.badgeWith j t) (T.badge j * pixelChip t),
    R.triangle X (T.badgeWith j t) v (T.badge j * pixelChip t),h.1]

end Reef.Banked
end OAI.NumberTheory.RankCircuits.Igneous.Freeze
