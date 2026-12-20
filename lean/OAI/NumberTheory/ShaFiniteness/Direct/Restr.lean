module

public import OAI.NumberTheory.ShaFiniteness.Flags.Interval
public import OAI.NumberTheory.ShaFiniteness.Flags.Push

/-!
# Restriction of flags to subobjects
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR
open Set (Iic)

universe u
variable {L : Type u} [RankLat L]

/-- Restrict a cut to a subobject. -/
def meetSub (a x : L) : Iic a := ⟨a ⊓ x, inf_le_left⟩

@[simp] lemma val_meetSub (a x : L) : (meetSub a x : L) = a ⊓ x := rfl

lemma push_meetSub (a : L) : Push 1 (meetSub a) where
  nonneg := zero_le_one
  bot := Subtype.ext (inf_bot_eq _)
  top := Subtype.ext (inf_top_eq _)
  gap_le x y := by rw [one_mul]; exact gap_inf_left_le ..

variable [FlagTheory.{u}]

/-- Restrict a flag to a subobject. -/
def restr (a : L) (x : F L) : F (Iic a) := pushF (meetSub a) x

lemma cut_restr (a : L) (x : F L) (t : ℝ) : cut (restr a x) t = meetSub a (cut x t) :=
  (push_meetSub a).cut_push (Y := F (Iic a)) x t

lemma coe_cut_restr (a : L) (x : F L) (t : ℝ) : (cut (restr a x) t).val = a ⊓ cut x t := by
  rw [cut_restr]; rfl

lemma monotone_restr (a : L) : Monotone (restr a) :=
  (push_meetSub a).push_mono

@[simp] lemma restr_zero (a : L) : restr a 0 = 0 :=
  (push_meetSub a).push_zero

@[simp] lemma restr_anchor (a : L) (t : ℝ) : restr a (anchor t) = anchor t :=
  (push_meetSub a).push_anchor t

@[simp] lemma restr_shift (a : L) (x : F L) (t : ℝ) :
    restr a (shift x t) = shift (restr a x) t :=
  (push_meetSub a).push_shift x t

@[simp] lemma restr_dil (a : L) (x : F L) (t : ℝ) :
    restr a (dil t x) = dil t (restr a x) :=
  (push_meetSub a).push_dil t x

@[simp] lemma restr_clip (a : L) (x : F L) (s t : ℝ) :
    restr a (clip x s t) = clip (restr a x) s t :=
  (push_meetSub a).push_clip x s t

lemma dist_restr_le (a : L) (x y : F L) : dist (restr a x) (restr a y) ≤ dist x y := by
  refine (sq_le_sq₀ dist_nonneg dist_nonneg).mp ?_
  simpa only [restr, pushF, one_mul] using (push_meetSub a).dist_push_sq_le (Y := F (Iic a)) x y

lemma continuous_restr (a : L) : Continuous (restr a) :=
  (push_meetSub a).continuous_push

end OAI.NumberTheory.ShaFiniteness
