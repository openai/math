module

public import OAI.NumberTheory.Transcendence.Schanuel.Register.ProductLaws
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.ProductMaps
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Adjunction

/-!
Register products and label operations commute whenever the label maps split componentwise.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Growth.LimitState Filter MovingFlags
open scoped Alphabet Matrix

variable [StateSpace.Facts]

namespace Register

variable {ι : Type} {B : ScaledFamily ι} {n m : ι → ℕ}

section
variable {α α' : Type} [Finite α] [Finite α'] (e : α ≃ α')
variable {β β' : Type} [Finite β] [Finite β'] (d : β ≃ β')
variable {f : ∀ i, ComplexDigits (n i) α → ComplexDigits (m i) β}
variable {g : ∀ i, ComplexDigits (n i) α' → ComplexDigits (m i) β'}
variable (h : B.QuasiAdditive f)
variable (sq : ∀ᶠ i in B.U, ∀ p,
  (ComplexDigits.reindex _ d) (f i p) =
    g i ((ComplexDigits.reindex _ e) p))

include h sq

theorem forward_on_reindex (t : ℝ)
    (x : Register B n α) :
    forward g t (reindex e x) = reindex d (forward f t x) := by
  unfold reindex
  rw [forward_relabel_square h (.addEquiv _) (.addEquiv _) (.of_eventually sq)]

theorem back_on_reindex (t : ℝ)
    (x : Register B m β) :
    back g t (reindex d x) = reindex e (back f t x) := by
  unfold reindex
  rw [back_relabel_square h (.addEquiv _) (.addEquiv _) (.of_eventually sq)]

end

section
variable {α₁ α₂ : Type} [Finite α₁] [Finite α₂]
variable {β₁ β₂ : Type} [Finite β₁] [Finite β₂]
variable {f₁ : ∀ i, ComplexDigits (n i) α₁ → ComplexDigits (m i) β₁} {f₂ : ∀ i, ComplexDigits (n i) α₂ → ComplexDigits (m i) β₂}
variable {g : ∀ i, ComplexDigits (n i) (α₁ ⊕ α₂) → ComplexDigits (m i) (β₁ ⊕ β₂)}
variable (h₁ : B.QuasiAdditive f₁) (h₂ : B.QuasiAdditive f₂)
variable (sq : ∀ᶠ i in B.U, ∀ p,
  (ComplexDigits.binary _ β₁ β₂).symm (Prod.map (f₁ i) (f₂ i) p) =
    g i ((ComplexDigits.binary _ α₁ α₂).symm p))

include h₁ h₂ sq

theorem forward_on_pair (t : ℝ)
    (x₁ : Register B n α₁) (x₂ : Register B n α₂) :
    forward g t (pair x₁ x₂) = pair (forward f₁ t x₁) (forward f₂ t x₂) := by
  unfold pair
  rw [forward_relabel_square (h₁.prod h₂) (.addEquiv _) (.addEquiv _) (.of_eventually sq),
    forward_pack h₁ h₂]

theorem back_on_pair (t : ℝ)
    (x₁ : Register B m β₁) (x₂ : Register B m β₂) :
    back g t (pair x₁ x₂) = pair (back f₁ t x₁) (back f₂ t x₂) := by
  unfold pair
  rw [back_relabel_square (h₁.prod h₂) (.addEquiv _) (.addEquiv _) (.of_eventually sq),
    back_pack h₁ h₂]

end

section
variable {J : Type} [Finite J] {α : J → Type} [∀ j, Finite (α j)]
variable {β : J → Type} [∀ j, Finite (β j)]
variable {f : ∀ j, ∀ i, ComplexDigits (n i) (α j) → ComplexDigits (m i) (β j)}
variable {g : ∀ i, ComplexDigits (n i) (Sigma α) → ComplexDigits (m i) (Sigma β)}
variable (h : ∀ j, B.QuasiAdditive (f j))
variable (sq : ∀ᶠ i in B.U, ∀ p,
  (ComplexDigits.sigma _ β).symm (fun j => f j i (p j)) =
    g i ((ComplexDigits.sigma _ α).symm p))

include h sq

theorem forward_on_deck (t : ℝ)
    (x : ∀ j, Register B n (α j)) :
    forward g t (deck x) = deck (fun j => forward (f j) t (x j)) := by
  unfold deck
  rw [forward_relabel_square (.piMap h) (.addEquiv _) (.addEquiv _) (.of_eventually sq),
    forward_packPi h]

theorem back_on_deck (t : ℝ)
    (x : ∀ j, Register B m (β j)) :
    back g t (deck x) = deck (fun j => back (f j) t (x j)) := by
  unfold deck
  rw [back_relabel_square (.piMap h) (.addEquiv _) (.addEquiv _) (.of_eventually sq),
    back_packPi h]

end

section
variable {J : Type} [Finite J]

variable {f : J → ∀ i, ComplexDigits (n i) Unit → ComplexDigits (m i) Unit}
variable {g : ∀ i, ComplexDigits (n i) J → ComplexDigits (m i) J}
variable (h : ∀ j, B.QuasiAdditive (f j))
variable (sq : ∀ᶠ i in B.U, ∀ p,
  (ComplexDigits.singles _ J).symm (fun j => f j i (p j)) =
    g i ((ComplexDigits.singles _ J).symm p))

include h sq

theorem forward_on_lineup (t : ℝ)
    (x : J → Register B n Unit) :
    forward g t (lineup x) = lineup (fun j => forward (f j) t (x j)) := by
  unfold lineup
  rw [forward_relabel_square (.piMap h) (.addEquiv _) (.addEquiv _) (.of_eventually sq),
    forward_packPi h]

theorem back_on_lineup (t : ℝ)
    (x : J → Register B m Unit) :
    back g t (lineup x) = lineup (fun j => back (f j) t (x j)) := by
  unfold lineup
  rw [back_relabel_square (.piMap h) (.addEquiv _) (.addEquiv _) (.of_eventually sq),
    back_packPi h]

end
end Register
end OAI.NumberTheory.Transcendence.Schanuel
