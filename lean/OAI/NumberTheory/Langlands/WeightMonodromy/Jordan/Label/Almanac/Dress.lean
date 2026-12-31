module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.PanelPermit
public import OAI.NumberTheory.Langlands.Panel.PanelLeft
import OAI.NumberTheory.Langlands.Panel.PanelRescale

/-!
# Dress the normalized DD with a given Panel
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac

def LeftOk : Prop :=
  ∀ {Ω : Type} [Fintype Ω] [Nonempty Ω] (b : Panel.Bundle (Ω × Book.Pad Ω)),
    b.panel.left.Sparse

variable {C D : Ac.{0}}
variable [Abel C] [Measured C] [LengthComplete C] [Abel D] [Measured D] [LengthComplete D]
variable {s b : Board} {n : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]

theorem dress (ok : LeftOk) (P : Panel (Ω × Book.Pad Ω) C D)
    (link : Link s b)
    (done : ∃ u : ℝ, 0 < u ∧ ∀ ℓ : Length C ℝ, (∀ X, ℓ X = u⁻¹ * len C X) →
      Nonempty (DD ℓ link (tol n) (tol (2^n)))) :
    ∃ d : PanelData Ω n link, d.panel.rate = P.rate := by
  obtain ⟨u, hu, done⟩ := done
  have hi := inv_pos.mpr hu
  obtain ⟨dd⟩ := done (len (C.rescale _ hi)) (fun _ => rfl)
  let B : Panel.Bundle (Ω × Book.Pad Ω) := {
    C := C.rescale _ hi
    D := D.rescale _ hi
    panel := P.rescale _ hi
    X := dd.X0
  }
  exact ⟨{
    C := B.C
    D := B.D
    panel := B.panel.left
    X := B.X
    sparse := ok B
    dd := dd
  }, rfl⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Label.Almanac
