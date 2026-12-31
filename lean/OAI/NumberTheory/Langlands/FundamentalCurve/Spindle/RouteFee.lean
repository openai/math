module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.AxFrame

/-!
# Routing tests
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open Entangle Var
variable {ι J : Type}

def cutback (r : ι → J) : Test J →ₗ[ℝ] Test ι where
  toFun A := fun b => (A b).submatrix r r
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (r : ι → J)

lemma cutback_sym (A) : cutback r (sym A) = sym (cutback r A) := rfl

lemma cutback_pos {A} (h : A ∈ tests J) : cutback r A ∈ tests ι :=
  fun b => (h b).submatrix _

set_option backward.isDefEq.respectTransparency.types false in
lemma cutback_probe (b x) : cutback r (probe b x) = probe b (x ∘ r) := by
  ext k
  simp [cutback,probe_apply]
  split <;> rfl

variable {M : ModeAlg} [Fintype ι] [Fintype J] {B C : Type}
variable (p : Frame M ι B) (q : Frame M J C)

lemma cutback_focus (f : B → C) (ray : ∀ x, p (x ∘ r) = q x ∘ f) (A) :
    M.focus p (cutback r A) = (M.focus q A).submatrix f f := by
  rw [← M.focus_sym, ← cutback_sym, ← M.focus_sym q A]
  apply test_induction (p := fun X => M.focus p (cutback r X) = (M.focus q X).submatrix f f)
  · intro X Y h k
    rw [map_sub,map_sub,map_sub,h,k]; rfl
  · intro b x
    rw [cutback_probe]
    rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl
    · rw [M.focus_probe,M.focus_probe,ray]; rfl
    · rw [M.focus_probe_one,M.focus_probe_one]; rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
