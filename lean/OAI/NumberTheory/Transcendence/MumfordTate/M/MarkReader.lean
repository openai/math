module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkChart
public import OAI.NumberTheory.Transcendence.MumfordTate.M.Specialize
public import OAI.NumberTheory.Transcendence.MumfordTate.M.Ray
public import OAI.NumberTheory.Transcendence.MumfordTate.M.CuspSeries
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Period

/-!
# Reading in de Rham

Interface for de Rham marking results at the cusp:
* `ArchMarker`: Archimedean agreement with Betti class.
* `MarkerDenom`: on a fortified stage, bounded global denominator
  in the pre-dilation parameter.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M

open AlgebraicGeometry Betti

class ArchMarker : Prop where
  cusp [StiffGeometry] (S : Stage) {I : Type} [Fintype I]
      (e : S.C.AffBasis S.r I) {v : S.hereB ℤ} (hv : S.IsBeacon v)
      (z : S.base.plane) (γ : Path S.base.anchor z) (h : S.base.InCusp γ) :
    ∃ c : I → ℂ,
      (∀ i, HasCuspSum z (S.series e i) (c i)) ∧
      (S.atPt (z:ℂ)).PeriodRel (.id _) S.r
        (∑ i, c i • S.specialize _ (S.on_complex z) (e i))
        ((S.atPt _).postS _ _ (Int.castAddHom _) (S.walk ℤ _ _ rfl (.mk γ) v))

class MarkerDenom : Prop where
  series (S : Stage) (p : Nat.Primes) (h : S.Fortified p)
      {I : Type} [Fintype I] (e : S.C.AffBasis S.r I) (i : I) :
    ∃ s : PowerSeries ℚ, L.PSDenom s ∧ S.series e i = PowerSeries.rescale (p.val : ℚ) s

end OAI.NumberTheory.Transcendence.MumfordTate.M
