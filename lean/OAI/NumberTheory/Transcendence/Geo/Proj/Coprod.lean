module

public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import OAI.NumberTheory.Transcendence.Geo.Point.Coprod
import OAI.NumberTheory.Transcendence.Geo.Proj.ProjectiveClopen

/-!
# Projectivity of finite coproducts of SFT schemes
-/

public section

open CategoryTheory Limits

namespace AlgebraicGeometry.SFT

variable {S : Scheme.{0}} {ι : Type*} [Finite ι] (A : ι → SFT S)

theorem isProjective_sigma :
    IsProjective (∐ A).π ↔ ∀ i, IsProjective (A i).π := by
  rw [IsProjective.iff_clopen_cover _ (fun i => (Sigma.ι A i).hom) (exists_sigmaι A)]
  exact forall_congr' fun i => by rw [(Sigma.ι A i).over]

theorem isQuasiProjective_sigma :
    IsQuasiProjective (∐ A).π ↔ ∀ i, IsQuasiProjective (A i).π := by
  rw [IsQuasiProjective.iff_clopen_cover _ (fun i => (Sigma.ι A i).hom) (exists_sigmaι A)]
  exact forall_congr' fun i => by rw [(Sigma.ι A i).over]

end AlgebraicGeometry.SFT
