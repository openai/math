module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Pour
import OAI.NumberTheory.Langlands.LatticeModifications.Hourglass.Lower
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.NearClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Exhibit
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Fits

/-!
# Pouring both ways for the actual stock
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass


open Patchwork FullTest Supply Vacuum Emission Filter

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
  {p : Mount U} {K : Ac.{0}} [Tensor K]
  {T : Theme I} {x : Years K T}
  {m n : T.Records} {r : I → RateCard} {w : Fibres x}
  {vol : (Col → ℝ) → ℝ}

/--
Effect under marked context and under physical faster context.
Assumes Charger; also FoilLaw (use the impeller), to open up `Passed` methods too.
-/
theorem tastes [FoilLaw] (ch : Charger) {z : p.Route x m} (s : p.Stitch x m n r w vol)
    (g : Weal z n r w vol) : Tasted z r := by
  have t (π) : (stock (destination z) π).Torch :=
    (hall (destination z) z.age_c).lightTorch π
  refine ⟨fun π => ?_, t⟩
  exact serves (endpoint z s.valid r) (wax_final z) (t π) (ch.ph s g) WhFull.Impeller.fits

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
