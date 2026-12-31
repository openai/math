module

public import OAI.NumberTheory.Langlands.Win.WinAbel
public import OAI.NumberTheory.Langlands.AFBasic

/-! Subobjects of windows correspond to compatible families of subobjects. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands

open scoped Ac
open Win

variable {C D : Ac} [Abel C] [Abel D] {X Y : Win C}

namespace Sb

/-- Component of a subobject. -/
def seg (S : Sb X) (a b : ℝ) : Sb (X a b) := (eval C a b).sub S

section
variable (S T : Sb X) (U : Sb Y) (f : Mor X Y) (a b : ℝ)

@[simp] theorem seg_range : f.range.seg a b = (f.seg a b).range :=
  (exact_eval ..).sub_range f

@[simp] theorem seg_ker : f.ker.seg a b = (f.seg a b).ker :=
  (exact_eval ..).sub_ker f

@[simp] theorem seg_push : (f.push S).seg a b = (f.seg a b).push (S.seg a b) :=
  (exact_eval ..).sub_push f S

@[simp] theorem seg_pull : (f.pull U).seg a b = (f.seg a b).pull (U.seg a b) :=
  (exact_eval ..).sub_pull f U

@[simp] theorem seg_sup : (S ⊔ T).seg a b = S.seg a b ⊔ T.seg a b :=
  (exact_eval ..).sub_sup S T

@[simp] theorem seg_inf : (S ⊓ T).seg a b = S.seg a b ⊓ T.seg a b :=
  (exact_eval ..).sub_inf S T

@[simp] theorem seg_bot : (⊥ : Sb X).seg a b = ⊥ := AF.sub_bot _
@[simp] theorem seg_top : (⊤ : Sb X).seg a b = ⊤ := AF.sub_top _

@[simp] theorem seg_prod : (S.prod U).seg a b = (S.seg a b).prod (U.seg a b) := by
  simp [prod]

theorem seg_isSub : IsSub X S.seg :=
  fun _ _ _ _ h k => Mor.sends_iff_push.mp ((change C h k).sends_sub S)

@[simp] theorem eval_sub : (eval C a b).sub S = S.seg a b := rfl

@[simp] theorem range_seg_incl : (S.incl.seg a b).range = S.seg a b := rfl

@[simp] theorem ker_seg_proj : (S.proj.seg a b).ker = S.seg a b :=
  ((exact_eval ..).sub_eq_ker_proj S).symm

@[simp] theorem seg_shift (t) : ((shift C t).sub S).seg a b = S.seg (a+t) (b+t) :=
  seg_range _ _ _

@[simp] theorem seg_map (F : AF C D) :
    ((map F).sub S).seg a b = F.sub (S.seg a b) :=
  (seg_range _ _ _).trans ((exact_eval ..).seq_sub F S)

end

theorem seg_mono {S T : Sb X} (h : S ≤ T) (a b) : S.seg a b ≤ T.seg a b := AF.sub_mono _ h

theorem seg_le_iff {S T : Sb X} : S ≤ T ↔ ∀ a b, S.seg a b ≤ T.seg a b := by
  refine ⟨fun h => seg_mono h, fun h => ?_⟩
  rw [← S.range_incl, ← T.ker_proj, Mor.range_le_ker_iff]
  refine Mor.seg_ext fun a b => ?_
  rw [Mor.seg_seq, Mor.seg_zero, ← Mor.range_le_ker_iff]
  simpa using h a b

theorem seg_ext {S T : Sb X} (h : ∀ a b, S.seg a b = T.seg a b) : S = T := by
  exact le_antisymm (seg_le_iff.mpr fun _ _ => (h ..).le)
    (seg_le_iff.mpr fun _ _ => (h ..).ge)

end Sb

namespace Win.IsSub

variable {S : ∀ a b, Sb (X a b)} (h : IsSub X S)

def sb : Sb X := h.incl.range

@[simp] theorem seg_sb (a b) : h.sb.seg a b = S a b := by simp [sb]

end Win.IsSub

end OAI.NumberTheory.Langlands
