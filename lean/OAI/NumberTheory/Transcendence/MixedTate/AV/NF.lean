module

public import OAI.NumberTheory.Transcendence.Arith.Galois
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Lift

/-!
# Fields of definition

Descent from qbar to number fields. We keep only two interfaces needed:
arbitrary good groups with finitely many marked points (for peak letters),
and AVs with all endomorphisms (for CM arguments).
-/

public section

open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

class NFTheory : Prop where
  desc_marks {G : AGp (Sp qbar)} (h : G.Good) {ι : Type} [Finite ι]
    (j : (ι → ℤ) →+ G.ratPt) :
    ∃ K₀ : IntermediateField ℚ ℂ, NumberField K₀ ∧
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K], K₀ ≤ K →
        ∃ (H : AGp (Sp K)) (b : Cart (Sp.map (inclQbar K).toRingHom) G H)
          (j' : (ι → ℤ) →+ H.ratPt), H.Good ∧ ∀ x, b.liftRat (j' x) = j x
  desc_av {A : AGp (Sp qbar)} (h : A.AbVar) :
    ∃ K₀ : IntermediateField ℚ ℂ, NumberField K₀ ∧
      ∀ (K : IntermediateField ℚ ℂ) [NumberField K], K₀ ≤ K →
        ∃ (B : AGp (Sp K)) (b : Cart (Sp.map (inclQbar K).toRingHom) A B),
          B.AbVar ∧ Function.Bijective b.liftEnd

end OAI.NumberTheory.Transcendence.AGp
