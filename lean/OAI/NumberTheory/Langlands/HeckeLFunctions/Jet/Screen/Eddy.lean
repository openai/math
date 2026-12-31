module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Run
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Jet.Screen.LeakBound
public import OAI.NumberTheory.Langlands.ED.Upper.UpperPath
import OAI.NumberTheory.Langlands.ED.Width.WidthCone
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Eddy criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Jet

open ED
open scoped Ac
variable {C : Ac.{0}} [Abel C] {d : ℕ}
  [Division] [PencilExtension.{0}] {D : Set (Width (Spread d))} {T : Target C}
  {A B : Diagram (Spread d) C} {v : ∀ W, Mor (A W) (B W)}
  {I : ∀ W, Sb (B W)}

theorem Screen.range_le (h : Screen T D A B v I)
    (hu : Upper D) {V : Width (Spread d)} (hV : V.Nonneg) :
    (v V).range ≤ I V := by
  have h0 := h.split 0 le_rfl
  rw [zero_smul] at h0
  refine hu.path_induction (h.mem Width.nonneg_zero) (by simpa using hV)
    (fun W => (v W).range ≤ I W) ?_ h0.ge
  intro U hU x hm hp h'
  have := h.reaches x hm
  rw [sub_add_cancel] at this
  exact this hU hp h'

theorem Screen.eddy (h : Screen T D A B v I)
    (hu : Upper D) (ℓ : Length C ℝ)
    {f : Width (Spread d) → ℝ} (hf : ∀ W ∈ D, f W = ℓ (A W))
    {n : ℕ} {E : ℝ}
    (hh : ℓ.sb (v (scale n (major d + major d))).ker ≤ E) :
    Eddy n (fun W => ℓ.sb (I W)) f E := by
  refine ⟨_, _, h.leaks ℓ (fun _ => h.range_le hu), hh, ?_⟩
  intro W hW
  rw [hf _ (h.mem hW)]
  rw [sub_sub_cancel, add_comm, Length.ker_add_rk]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Jet
