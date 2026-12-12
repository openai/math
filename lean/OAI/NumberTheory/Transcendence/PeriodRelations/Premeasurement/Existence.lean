module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement.Conditions
public import OAI.NumberTheory.Transcendence.PeriodRelations.FiniteMeasurement.IntegralModels
import OAI.NumberTheory.Transcendence.Geo.Smooth.Basic


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement

open AlgebraicGeometry CategoryTheory Polynomial MumfordTate.M Betti Filter

/-- Scene from line with logarithmic compactification. -/
abbrev ofLine {n r : ℕ} {ι A : Type} [Fintype ι] [CommRing A]
    (C : NcfLine (Cube (Fin n)) ι A) (b : C.Beacon r) :
    Scene n r A where
  F := C.affine
  beacon := b
  d := C.d
  coeff_zero := C.aff.coeff_zero
  coeff_one := C.aff.coeff_one
  sep := C.aff.sep
  leading := C.aff.leading
  projective := C.projective_chart C.aff
  smoothAt j x h := by
    refine Scheme.Hom.SmoothAt.baseChange (C.affineCart.app j).pb
      ((C.ncf.ncf j).smooth _ ?_)
    rw [← Scheme.Hom.comp_apply, (C.affineCart.app j).pb.w, Scheme.Hom.comp_apply]
    have : (C.affine.obj j).π x ∉ (C.D.comap C.aff.inc).support := by
      rw [C.aff.divisor, Sp.mem_support_ideal, Ideal.span_singleton_le_iff_mem]
      exact h
    rw [Scheme.IdealSheafData.support_comap] at this
    exact this

/-- There is a shining disk. Moreover any two yield the same class
up to continuation (single monodromy orbit). -/
class Flashes : Prop where
  disk {n r : ℕ} {A : Type} [CommRing A] (S : Scene n r A) (s : A →+* ℂ) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ hε : (0 : ℂ) ∈ Metric.closedBall 0 ε,
      ∃ y : S.Over s (Metric.closedBall 0 ε) ℤ, Shines s S.beacon hε y
  exists_fromCusp [StiffGeometry] {n r : ℕ} {A : Type} [CommRing A]
      (S : Scene n r A) (s : A →+* ℂ) (z : S.plane s) :
    ∃ v, S.FromCusp s z v
  orbit [StiffGeometry] {n r : ℕ} {A : Type} [CommRing A]
      {S : Scene n r A} {s : A →+* ℂ}
      {z w : S.plane s} {v v'}
      (h : S.FromCusp s z v) (h' : S.FromCusp s w v') :
    ∃ p : Curves.πpath z w, S.tr s ℤ p v = v'

/-- Every sufficiently high twist of any Nori system occurs in
the shadow of a premeasurement. -/
def Existence : Prop :=
  ∀ [StiffGeometry] {k : Type} [Field k] [CharZero k] (s : k →+* ℂ)
    {m : Type} [DecidableEq m] [Fintype m]
    (Y : GSys s m), IsNori s Y →
    ∀ᶠ e : ℕ in atTop,
      ∃ (n r : ℕ) (ι : Type) (_ : Fintype ι)
        (C : NcfLine (Cube (Fin n)) ι k) (b : C.Beacon r),
      let S := ofLine C b
      FiniteMeasurement.Toric b ∧ 2 ≤ S.d.natDegree ∧
      ∀ᶠ a : ℚ in nhdsWithin 0 (Set.Ioi 0),
        ∃ (P : Shape) (z : S.plane s) (ha : s (a : k) = (z : ℂ))
          (D : Seat S P s z),
        D.Valid ∧ D.Stable a ha ∧
        (Y.tateTwist (GSys.tate s) e).Subquotient (D.univ a ha)

end OAI.NumberTheory.Transcendence.PeriodRelations.Premeasurement
