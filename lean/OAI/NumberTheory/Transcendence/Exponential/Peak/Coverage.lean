module

public import OAI.NumberTheory.Transcendence.Exponential.Peak.Defs
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Lift

/-!
# Coverage for peak data

EP §R. The good-group condition holds for groups with the required
extension shape, on any model. Raw peak data over qbar have models
as in §R. Use together with `PeakFacts` for existence of frames and
for the letter implementation.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Exponential
open AlgebraicGeometry CategoryTheory

namespace Peak

def Shape (G : AGp (Sp qbar)) : Prop :=
  ∃ (V T A : AGp (Sp qbar)), V.IsVector ∧ T.IsTorus ∧ A.AbVar ∧
    ∃ (i : V.prod T ⟶ G) (p : G ⟶ A), AGp.Extension i p

lemma extensionType_iff {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type}
    (P : Peak K ι) : P.ExtensionType ↔ Shape (P.G.baseChange (geomBase K)) :=
  Iff.rfl

end Peak

open Peak

structure PeakCoverage : Prop where
  good {K : IntermediateField ℚ ℂ} [NumberField K] {H : AGp (Sp K)} :
    Shape (H.baseChange (geomBase K)) → H.Good
  model (G : AGp (Sp qbar)) (hs : Shape G) (r : ℕ) (j : (Fin r → ℤ) →+ G.ratPt)
    (hb : Function.Bijective (AGp.Lambda.comparison G j (fiber qbar))) :
    ∃ K₀ : IntermediateField ℚ ℂ, NumberField K₀ ∧
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K], K₀ ≤ K →
        ∃ (H : AGp (Sp K)) (b : AGp.Cart (geomBase K) G H)
            (j' : (Fin r → ℤ) →+ H.ratPt),
          (∀ x, b.liftRat (j' x) = j x) ∧
          Shape (H.baseChange (geomBase K)) ∧
          Function.Bijective (AGp.Lambda.comparison H j' (fiber K))

end OAI.NumberTheory.Transcendence.Exponential
