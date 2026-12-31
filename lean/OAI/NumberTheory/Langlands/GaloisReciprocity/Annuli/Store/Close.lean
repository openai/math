module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.AnnuliTheorem
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Store.Guarantee
public import OAI.NumberTheory.Langlands.Tower.Move
import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Sweep.LocalTheorem
import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Transport.MoveClosure
import OAI.NumberTheory.Langlands.Tilt.TiltClosed

/-!
# Pressure part of the closure

Remaining price-bound objective: Supply for an appropriate family of venues.
Also to discharge local-field laws, and upstream work.

-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Store

abbrev Permits := ∀ (p : ℕ) [Fact p.Prime], Venue p → Prop

/-- Supply of stores after suitable finite coefficient enlargement. -/
def Supply [PeriodRings] (ok : Permits) : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] {d : ι → ℕ}
    {f : Frame p d (QpBar p)} {k : ℕ} {sharp : Bool}, f.Valid k sharp →
      ∃ S : Finset (QpBar p),
        ∀ (L : Type) [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
          (e : L →+* QpBar p), Isometry e → (↑S ⊆ Set.range e) →
          ∀ f' : Frame p d L, f'.MapsTo e f → Works (ok p) f' k sharp

theorem close [PeriodRings] [Tower.MoveAPI] {ok : Permits} (v : Supply ok)
    (lf : ∀ (p : ℕ) [Fact p.Prime], LExt.Theory p) :
    ∃ _ : Pricer, AnnuliTheorem ∧ (∀ (p : ℕ) [Fact p.Prime], Guarantees p (ok p)) := by
  let := pricePredicate ok
  refine ⟨pricePredicate ok, ⟨?_⟩, fun p _ ↦ ?_⟩
  · intro p _ ι _ d f k sharp h
    obtain ⟨S, a⟩ := v h
    let := lf p
    refine ⟨S, fun L _ _ _ e he hs f' hmap ↦ ?_⟩
    exact eventual_guarantee (Sweep.theorem_sweep (LExt.tilt_rat p)) (Transport.moves p)
      (a L e he hs f' hmap)
  · let := lf p
    exact @combine p _ _ ok

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Store
