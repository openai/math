module

public import OAI.NumberTheory.Langlands.Layout.Stitch
public import OAI.NumberTheory.Langlands.Ac.Rescale

/-!
# The same layout after changing length normalization
-/

public section

namespace OAI.NumberTheory.Langlands

variable {C : Ac} [Abel C] [Measured C] {X Y : C} {ι κ : Type*}
variable (k : ℝ) (hk : 0 < k)

namespace RelA

lemma dist₁_rescale (R S : RelA X Y) :
    R.dist₁ (len (C.rescale k hk)) S = k * R.dist₁ (len C) S :=
  Ac.sbDist_rescale ..

lemma rank_rescale (R : RelA X Y) :
    R.rank (len (C.rescale k hk)) = k * R.rank (len C) :=
  (mul_sub ..).symm

set_option backward.isDefEq.respectTransparency.types false in
lemma defect_rescale (R : RelA X Y) :
    R.defect (len (C.rescale k hk)) = k * R.defect (len C) := by
  rw [defect, rank_rescale, defect, mul_sub, mul_add, mul_left_comm 2 k]
  rfl

end RelA

namespace Layout

lemma defect_rescale (L : Layout X ι) :
    L.defect (len (C.rescale k hk)) = k * L.defect (len C) :=
  RelA.defect_rescale (C := C) ..

variable {L : Layout X ι} {M : Layout X κ} {ε : ℝ}

lemma Aligns.rescale {M : Layout X ι} (h : L.Aligns (len C) M ε) :
    L.Aligns (len (C.rescale k hk)) M (k * ε) := by
  obtain ⟨R,h₁,h₂,h₃,h₄⟩ := h
  exact ⟨R,h₁,(R.defect_rescale _ _).trans_le (mul_le_mul_of_nonneg_left h₂ hk.le),
    (RelA.dist₁_rescale (C := C) ..).trans_le (mul_le_mul_of_nonneg_left h₃ hk.le),
    (RelA.dist₁_rescale (C := C) ..).trans_le (mul_le_mul_of_nonneg_left h₄ hk.le)⟩

lemma Refines.rescale {f : ι → κ} (h : L.Refines (len C) M f ε) :
    L.Refines (len (C.rescale k hk)) M f (k * ε) :=
  Aligns.rescale k hk h

lemma Stitch.rescale {R : ι → κ → Prop} (h : L.Stitch (len C) M R ε) :
    L.Stitch (len (C.rescale k hk)) M R (k * ε) := by
  obtain ⟨E,e,a,b,N,h₀,h₁,h₂,h₃⟩ := h
  exact ⟨E,e,a,b,N,h₀,(N.defect_rescale _ _).trans_le (mul_le_mul_of_nonneg_left h₁ hk.le),
    h₂.rescale _ _, h₃.rescale _ _⟩

end Layout

end OAI.NumberTheory.Langlands
