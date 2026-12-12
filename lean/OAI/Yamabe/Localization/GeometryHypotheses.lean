module

public import OAI.Yamabe.Localization.GeometryPath
public import OAI.Yamabe.PairedFillings.Compatibility

/-!
Geometric hypotheses for localization at a fixed filling index.
-/

namespace OAI

@[expose] public noncomputable section

open Set Filter

namespace Yamabe.Localization
open Manifolds

/-- At every sufficiently large depth, there is a compatible pair whose new filling is X. The
coarse geometry bound precedes the choice of torsion tolerance. -/
def GeometricInput (j : ℕ) (X : MeasuredManifold.{0} (Rn 4)) : Prop :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ ν ∈ Ioc (0 : ℝ) 1, ∃ coreModel : Holonomy.CoreModel, coreModel.Regular ∧
    ∃ C : ℝ, B ≤ C ∧ ∀ e ∈ Ioc (0 : ℝ) 1, ∀ᶠ R in atTop,
      ∃ s : PairedFillings, s.index = j ∧ s.Compatible ∧ s.filling .new = X ∧
        Nonempty (GeometryPath s coreModel B ν C R e)

end Yamabe.Localization

end

end OAI
