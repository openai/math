module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Frame.Valid.FrameValid
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Promise

/-!
# Transfer from geometric frames to promises
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli

/-- Interface used to export the price estimate of Paper 8. -/
class AnnuliTheorem [PeriodRings] [Pricer] : Prop where
  promise {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {d : ι → ℕ}
      {f : Frame p d (QpBar p)} {k : ℕ} {sharp : Bool} (hf : f.Valid k sharp) :
    ∃ S : Finset (QpBar p),
      ∀ (L : Type) [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
        (e : L →+* QpBar p), Isometry e → (↑S ⊆ Set.range e) →
        ∀ f' : Frame p d L, f'.MapsTo e f →
          ∀ᶠ c in atTop, f'.Promise k sharp c

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli
