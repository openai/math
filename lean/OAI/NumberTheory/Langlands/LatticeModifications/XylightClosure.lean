module

public import OAI.NumberTheory.Langlands.LatticeModifications.Xylight.Beaming
import OAI.NumberTheory.Langlands.Probe.Dyadic.Closure
import OAI.NumberTheory.Langlands.DG.DeepClose

/-!
# Charter and Compass recognition
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Licence

attribute [local instance] DG.roofLaw

theorem Charter.shines {ι : Type} [Fintype ι] {d : ι → ℕ}
    {S : Test ι} {M : Metal} {V} (c : Charter d S M V) :
    Xylight.Shines S d (fun x j => (x j).val) M V := by
  exact Xylight.charter (Probe.Dyadic.radiance d) c

end OAI.NumberTheory.Langlands.LatticeModifications.Licence

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bright

attribute [local instance] DG.roofLaw

theorem Compass.beam {ι σ : Type} [Fintype σ] {S : Test ι} {M : Metal} {b : ℕ}
    {s : Lab.Stencil σ ι} {d : σ → ℕ}
    (c : Compass S M b) (r : Ruler S s d) :
    Xylight.Beam s d c := by
  exact Xylight.beaming (Probe.Dyadic.radiance d) c r

end OAI.NumberTheory.Langlands.LatticeModifications.Bright
