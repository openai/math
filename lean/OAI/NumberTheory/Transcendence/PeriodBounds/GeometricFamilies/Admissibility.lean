module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Polarizations.Glow
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.RegularSingularity
public import OAI.NumberTheory.Transcendence.IteratedPeriods.BoundaryDiskTests
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization.Graphs
public import OAI.NumberTheory.Transcendence.GeometricPeriods.Core.Bases

/-!
# At the fringe

*Arithmetic estimates* §8. Certificates on marked systems: graded polarizability
and boundary admissibility including infinity, to be used / read
on variations of mixed Hodge structure.

* `HodgeSystem.GradedPolarization`: polarization on a grade, in flat rational coordinates.
* `HodgeSystem.DiskAdmissibility`: disk certificate.
* `HodgeSystem.Admissibility`: both certificates.
* `GradedPolarizationLaws`: coverage of cohomology generators and the resulting systems.
* `ProjectivePolarizations`: pure polarization (smooth projective), standalone helper.

Uses/adapts project throughout. Especially:
* earlier N3 (IteratedPeriods) museum, VMHS, arc and polarity languages;
* geometric cohomology packets, HodgeSystem variation syntax and presentation tests in this project.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open Groups Matrix

namespace MarkedSystems.HodgeSystem

variable {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type} [DecidableEq n] [Fintype n]

/-- A flat rational polarization on a graded piece, given by
a single matrix `B` in marked coordinates. `form` tests on
vectors in W[w], including that the radical is W[w−1].
Convention of OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization: pairing into the twist
of type (w,w), with Weil positivity. -/
structure GradedPolarization (V : HodgeSystem p H n) (w : ℤ) (B : Matrix n n ℂ) : Prop where
  rational : IsRationalPoint ℚ B
  form (s : H.Mark) :
    OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization.Form w ((V.fiber s).W (w-1)) ((V.fiber s).W w) (V.fiber s).action B
  transition (s t : H.Mark) (e : H.loc s = H.loc t)
      (x : n → ℂ) (hx : x ∈ (V.fiber s).W w)
      (y : n → ℂ) (hy : y ∈ (V.fiber s).W w) :
    let g := (V.shift s t e).val.map (algebraMap ℚ ℂ)
    g *ᵥ x ⬝ᵥ B *ᵥ (g *ᵥ y) = x ⬝ᵥ B *ᵥ y

open OAI.NumberTheory.Transcendence.IteratedPeriods IteratedPeriods.BoundaryDisk

/-- Admissibility certificate on the punctured disk with continuous
markings `u` on the log cover, step (inverse monodromy) `T`. -/
structure DiskAdmissibility (V : HodgeSystem p H n) (u : ℂ → H.Mark) (T : Matrix n n ℂ) : Prop where
  step : ∀ᶠ z in highIm, ∃ e, T = (V.shift (u z) (u (z+1)) e).val.map (algebraMap ℚ ℂ)
  weight (w : ℤ) : ((V.fiber H.zero).W w).map T.mulVecLin ≤ (V.fiber H.zero).W w
  flag : ∀ᶠ z in highIm, ∀ i, (V.fiber (u (z+1))).F i = ((V.fiber (u z)).F i).map T.mulVecLin
  admissible : AdmissibleBoundary T (V.fiber H.zero).W (fun z => (V.fiber (u z)).F)

/-- Certificate for graded polarizability and boundary admissibility.
Monodromy tests in meromorphic coordinates, sufficient also for disks
about infinity in any algebraic compactification. -/
structure Admissibility (V : HodgeSystem p H n) : Prop where
  polar (w : ℤ) : ∃ B, V.GradedPolarization w B
  disk (f : ℂ → H.Pt) (h : ∀ a : H.A, MeromorphicAt (fun z => f z a) 0) :
    ∃ u T, (∀ᶠ z in highIm, ContinuousAt u z ∧ H.loc (u z) = f (diskParameter z)) ∧ V.DiskAdmissibility u T

end MarkedSystems.HodgeSystem

namespace GeometricFamilies

open AlgebraicGeometry MarkedSystems

/-- Smooth projective source: polarization in pure weight `i`. -/
class ProjectivePolarizations : Prop where
  polar_single {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
      {V : HodgeSystem p H n} {Y : SchFT H.A} {i : ℤ}
      (h : Smooth Y.π) (k : IsProjective Y.π) (m : Marking H n (.single Y) i) :
    m.DefinesRail V → ∃ B, V.Glow i B

/-- Admissibility boundary and graded polarization, for geometric sources
(including without a de Rham frame) and their combinations.
Also a common local version (`DigitRing`, thus allowing also dual). -/
class GradedPolarizationLaws : Prop where
  source {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
      {V : HodgeSystem p H n} {X : Cell (SchFT H.A)} {i : ℤ}
      (h : Source X) (m : Marking H n X i) :
    m.DefinesRail V → V.Admissibility

  presented {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
      (P : Panel p H n) (h : P.Presented) : P.Admissibility

  local_spool {p : ℕ} [Fact p.Prime] {H : Hall} {n : Type} [DecidableEq n] [Fintype n]
      (V : HodgeSystem p H n) (h : V.Horizontal)
      (k : ∀ x : H.Pt, ∃ (J : Hall) (f : Pass J H) (y : J.Pt) (P : Panel p J n),
        f.Principal ∧ f.pt y = x ∧ P.toHodgeSystem = V.pull f ∧ P.DigitRing) :
    V.Admissibility

end GeometricFamilies
end OAI.NumberTheory.Transcendence.PeriodBounds
