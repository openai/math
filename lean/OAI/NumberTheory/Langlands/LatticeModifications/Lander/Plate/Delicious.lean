module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.Caloric
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Positive

/-!
# Positive checks realizing the exact stationary volume
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate

open Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script}

def Delicious (P : Plate l E s) : Prop :=
  ∀ {I : Type} {U : UFrame I} {y} (t : Terrain l y)
    {W : I → ℝ} (d : Deck U) (m : (s.theme I).Records),
    (∀ᶠ i in U.f, 1 ≤ W i) → (P.film.patch (fun _ => t)).OK d m →
    ∀ {f}, d.Under f → Terrain.Fits f t →
    ∀ {g : Face} {i}, d.Covers g → g.slots = {i} →
    ∃ vol,
      Positive U m.kit g m.scale (((P.film.years W).machine m).book)
        (fun j => ((P.film.years W).lamp m j).cost) vol ∧
      (∀ z, g.White z → 0 < vol (fun i => z i)) ∧
      ∀ z : PIT.Qty, vol (fun i => z i) = volume t g z

end OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate
