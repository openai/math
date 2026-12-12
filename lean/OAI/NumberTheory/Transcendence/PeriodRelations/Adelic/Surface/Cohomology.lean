module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Equations
public import OAI.NumberTheory.Transcendence.Geo.Betti.Wrapper
public import OAI.NumberTheory.Transcendence.Geo.Betti.CoeffH
public import OAI.NumberTheory.Transcendence.Geo.Betti.Cup
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Hodge

/-!
# Surface cohomology notation

Degree-two Betti cohomology with real coefficients is convenient for the
integral lattice, Hodge locus, and intersection form.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface

open Betti

abbrev idC := Sp.pt (RingHom.id ℂ)

section
variable (X : SchFT ℂ)

abbrev H2 := cohom ℝ (X.pt idC) 2

/-- The image lattice, i.e., mod torsion. -/
def lattice : Submodule ℤ (H2 X) := LinearMap.range (extendH ℤ ℝ _ 2)

/-- Fil^1 (complex). -/
def filOne : Submodule ℂ (cohom ℂ (X.pt idC) 2) :=
  ((Cell.single X).F (RingHom.id _) 2 1).map (Cell.singleB idC ℂ 2 X).toLinearMap

/-- Real Hodge lattice ambient subspace. -/
def hdg : Submodule ℝ (H2 X) :=
  ((filOne X).restrictScalars ℝ).comap (extendH ℝ ℂ _ 2)

/-- Cup into degree four. -/
abbrev cup2 : H2 X →ₗ[ℝ] H2 X →ₗ[ℝ] cohom ℝ (X.pt idC) 4 := cupH rfl

end

namespace Deg

variable (n : Deg)

abbrev X (s : n.Space) : SchFT ℂ := (n.eqn s).scheme

abbrev PP := PSpace.rel n.fmt.J (Sp ℂ)

abbrev Good (s : n.Space) : Prop := (n.eqn s).Good

/-- Restriction from the ambient space. -/
abbrev ambient (s : n.Space) : H2 n.PP →ₗ[ℝ] H2 (n.X s) :=
  pullH ℝ ((n.eqn s).ι.an idC) 2

end Deg
end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface
