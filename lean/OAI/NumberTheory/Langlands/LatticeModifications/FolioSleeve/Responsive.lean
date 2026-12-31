module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Legible.Luggage
public import OAI.NumberTheory.Langlands.LatticeModifications.Strings.Tuning

/-!
# Billing interface for vacuum
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open Supply

open Vacuum Filter

namespace Scheme

structure Responsive (S : Scheme) (d : Draft) (T : Tray)
    (R C ε ξ : ℝ) (τ : Tune) : Prop where
  legible : S.Legible d T
  charges {s : ℕ} {F : Face} {A : Tokens} :
    F ⊆ S.shape → s ∈ F.slots → Bill T s A → A.Nonempty →
    ∃ (a δ : ℝ) (t : Strings.Tuning), t.arity = S.arity ∧
      Strings.Fee (T.shelf F) s (S.tint s) (S.cell d A) a t ∧
      0 < δ ∧ a ≤ C ∧
      δ ≤ a - t.debt (S.dust d A) ∧ a - t.debt (S.dust d A) ≤ ξ ∧
      ∀ Y ∈ S.dust d A, t.width Y ≤ min (R+C) (τ.grain (R+C) ε δ)

end Scheme

class ResponseLaw : Prop where
  responsive {I : Type} {U : UFrame I} {D : Deck U} {t : Tempo U} {S : Scheme}
    (h : S.Choir D t) (τ : Tune) (R ε ξ : ℝ) (hr : 0 < R) (he : 0 < ε) (hx : 0 < ξ) :
    ∀ᶠ i in U.f, ∃ C > 0, S.Responsive (t.design.seq i) (D.tray i) R C ε ξ τ

end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
