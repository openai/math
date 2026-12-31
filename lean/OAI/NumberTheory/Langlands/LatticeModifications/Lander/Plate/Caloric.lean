module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.LanderPlate
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tandem
public import OAI.NumberTheory.Langlands.LatticeModifications.Pigment

/-!
# Exact calories at a single slot

This condition on a plate concerns a station on just one face,
at fixed terrain, no comparison across stations needed.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate
open Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
    {l : S.Scope p} {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script}

def volume {y} (t : Terrain l y) (g : Face) (x : PIT.Qty) : ℝ :=
  S.clock.lenRR 0 (S.clock.bleed (t.sched.paint g (fun i => x i)))

def Caloric (P : Plate l E s) : Prop :=
  ∀ {I : Type} {U : UFrame I} {y} (t : Terrain l y)
    {W : I → ℝ} (d : Deck U) (m : (s.theme I).Records),
    U.CI → (∀ᶠ i in U.f, 1 ≤ W i) → (P.film.patch (fun _ => t)).OK d m →
    ∀ {f}, d.Under f → Terrain.Fits f t →
    ∀ {g : Face} {i}, d.Covers g → g.slots = {i} →
      Cuisine.Calories (m.station U g) ((P.film.years W).lamp m) (volume t g)

end OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate
