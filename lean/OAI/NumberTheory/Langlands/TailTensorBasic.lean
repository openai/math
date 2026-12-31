module

public import OAI.CategoryTheory.Langlands.TailTensor
public import OAI.NumberTheory.Langlands.TailProj
public import OAI.NumberTheory.Langlands.TensorSb
import OAI.NumberTheory.Langlands.AFExact
import OAI.CategoryTheory.Langlands.TensorBiadditivity

/-!
# Tensor and tail projections
-/

public section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac
open Depths

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
variable [SemTensor C] [TailTensor C]

/-- Available in local models. -/
instance (priority := low) : TensorRightExact C where
  tLeft_rightExact := TailTensor.rightExact
  tRight_rightExact Y := (TailTensor.rightExact Y).of_iso {
    app X := tBraid Y X
    natural f := tBraid_nat (aid Y) f
  }

theorem tau_tensor_right (t : ℝ) (X Y : C) : tau t (X ⊗ₒ Y) = tau t X ▷ₐ Y := by
  apply (tBraid X Y).hom_isIso.cancel_right.mp
  rw [tau_nat, tau_tensor, tBraid_nat]

variable {X Y Z W : C} {d : ℝ}

theorem Depths.Killed.tensor_left (hx : Killed d X) (Y : C) : Killed d (Y ⊗ₒ X) := by
  rw [killed_iff_tau, tau_tensor, killed_iff_tau.mp hx]
  simp

theorem Depths.Killed.tensor_right (hx : Killed d X) (Y : C) : Killed d (X ⊗ₒ Y) := by
  rw [killed_iff_tau, tau_tensor_right, killed_iff_tau.mp hx]
  simp

namespace TailProj

variable {p : Mor X Y}

theorem tensor_left (hp : TailProj d p) (Z : C) : TailProj d (Z ◁ₐ p) := by
  obtain ⟨h,k⟩ := tLeft_rightExact Z hp.exact hp.epic
  exact ⟨k, by rw [tau_tensor]; exact h⟩

theorem tensor_right (hp : TailProj d p) (Z : C) : TailProj d (p ▷ₐ Z) := by
  obtain ⟨h,k⟩ := tRight_rightExact Z hp.exact hp.epic
  exact ⟨k, by rw [tau_tensor_right]; exact h⟩

theorem tensor {q : Mor Z W} (hp : TailProj d p) (hq : TailProj d q) : TailProj d (p ⊗ₐ q) := by
  rw [← wr_seq_wl]
  exact (hp.tensor_right Z).post ((hq.tensor_left Y).isIso (hp.killed.tensor_right Z))

end TailProj

theorem tailProj_winTail (d : ℝ) (X : C) : TailProj d (winTail d X) :=
  ⟨winTail_epi _ _, winTail_exact _ _⟩

end OAI.NumberTheory.Langlands
