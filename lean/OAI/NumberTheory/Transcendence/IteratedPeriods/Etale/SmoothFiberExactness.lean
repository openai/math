module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.GeometricFiberExactness
public import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.AlgebraicallyClosedFiber
public import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.FiberContinuity
public import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.BettiPathComparison

import OAI.NumberTheory.Transcendence.Geo.Limit.Examples
import Mathlib.Algebra.Algebra.Hom.Rat
import OAI.NumberTheory.Transcendence.Basic
import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.EtaleTransport.LocalSystems
import Mathlib.FieldTheory.IsAlgClosed.Classification
import Mathlib.RingTheory.Etale.Field
import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.AlgebraicLift

/-!
# Smooth-base comparison from geometric fiber exactness

Descend exactness to strict local rings by continuity and algebraic field
extension. The resulting universal comparison of germs supplies an étale
local system compatible with Betti transport.
-/

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Etale

open CategoryTheory AlgebraicGeometry Cell Spread Arch

variable (h : GeometricFiberExactness)

section strict

include h

variable [EtCellContinuous.{0}] [EtFinite] {m : ℕ} [NeZero m] {i : ℤ}
variable {K : Type} [Field K] [CharZero K] [IsAlgClosed K] [Countable K]
  [Nonempty (K →+* ℂ)]

omit [EtCellContinuous.{0}] in
lemma fiberExactness_of_finiteType {S : Scheme.{0}} [IsAffine S]
    (p : S ⟶ Sp K) [Smooth p] {A : Cell (SFT S)} (ha : BettiStiff A)
    {T : Scheme.{0}} (u : T ⟶ S) [IsSFT u] (x : T.GeomPt) :
    FiberExactness (A.bch u) m i x := by
  obtain ⟨y,e⟩ := PeriodRelations.Adelic.Relative.EtaleTransport.centers (u ≫ p) x.center
  exact (h p A ha u (A.isCart_bc u) m i y).of_geometricPoint
    (u ≫ p ≫ Sp.map (algebraMap ℚ K)) e

lemma fiberRestrictionBijective_of_algClosed {R : Type} [CommRing R] (p : Sp R ⟶ Sp K) [Smooth p]
    {A : Cell (SchFT R)} (ha : BettiStiff A)
    {L : Type} [CommRing L]
    {B : Cell (SchFT L)} {v : Sp L ⟶ Sp R} {f : Along B A v} (hf : f.IsCart)
    (x : (Sp L).GeomPt) (hx : IsStrictCenter x.center) : FiberRestrictionBijective B m i x := by
  classical
  let := (Sp.pre v).toAlgebra
  let P := (RingTower.fg R L).spec
  let D := Algebra.adjoin R ((∅ : Finset L) : Set L)
  let d : P.obj ⊥ ⟶ Sp R := Sp.map (algebraMap R D)
  have e : P.map (bot_le (a := ⊤)) ≫ d = v := by
    change Sp.map D.val.toRingHom ≫ Sp.map _ = _
    rw [← Sp.map_comp]
    exact Sp.map_pre v
  refine fiberExactness_of_tower P (fun _ => P.map bot_le ≫ d)
    (fun _ _ a => P.map_comp_assoc bot_le a _) e hf x hx ?_
  intro j
  suffices IsSFT (P.map (bot_le (a := j.val)) ≫ d) by exact fiberExactness_of_finiteType h p ha _ _
  obtain ⟨j,hj⟩ := j
  lift j to Finset L using hj
  let E := Algebra.adjoin R (j : Set L)
  let t : D →ₐ[R] E := Subalgebra.inclusion (Algebra.adjoin_mono (by simp))
  change IsSFT (Sp.map t.toRingHom ≫ Sp.map (algebraMap R D))
  rw [← Sp.map_comp, show t.toRingHom.comp (algebraMap R D) = algebraMap R E from
    RingHom.ext t.commutes]
  have : LocallyOfFiniteType (Sp.map (algebraMap R E)) :=
    HasRingHomProperty.Spec_iff.mpr
      (RingHom.finiteType_algebraMap.mpr (RingTower.finiteType_fg R L j))
  exact {}

end strict

include h
variable [EtCellContinuous.{0}] [EtFinite]

open scoped TensorProduct
open Cardinal

variable {R : Type} [CommRing R] [Algebra ℚ R] [Algebra.Smooth ℚ R]

lemma fiberRestrictionBijective_of_smooth (K : Type) [Field K] [CharZero K] [IsAlgClosure ℚ K]
    {A : Cell (SchFT R)} (ha : BettiStiff A)
    {L : Type} [CommRing L] [StrictHenselian L]
    {B : Cell (SchFT L)} {v : Sp L ⟶ Sp R} {f : Along B A v} (hf : f.IsCart)
    (m : ℕ) [NeZero m] (i : ℤ) (x : (Sp L).GeomPt) (hx : IsStrictCenter x.center) :
    FiberRestrictionBijective B m i x := by
  have : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ
  have : Countable K :=
    mk_le_aleph0_iff.mp (by simpa using Algebra.IsAlgebraic.cardinalMk_le_max ℚ K)
  have : Nonempty (K →+* ℂ) := ⟨(IsAlgClosed.lift (R := ℚ) (S := K) (M := ℂ)).toRingHom⟩
  let D := K ⊗[ℚ] R
  let j : R →ₐ[ℚ] D := Algebra.TensorProduct.includeRight
  let w := Sp.map j.toRingHom
  let p := Sp.map (algebraMap K D)
  have : Smooth p :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr inferInstance)
  let := ((Sp.pre v).comp (algebraMap ℚ R)).toAlgebra
  obtain ⟨fs⟩ := exists_algHom_of_strictHenselian (K := K) (L := L)
  let fv := (Sp.pre v).toRatAlgHom
  let r : D →ₐ[ℚ] L := Algebra.TensorProduct.lift fs fv (fun _ _ => Commute.all ..)
  have e : Sp.map r.toRingHom ≫ w = v := by
    have e : r.toRingHom.comp j.toRingHom = Sp.pre v :=
      congrArg AlgHom.toRingHom
        (Algebra.TensorProduct.lift_comp_includeRight' fs fv fun _ _ => Commute.all ..)
    unfold w
    rw [← Sp.map_comp, e, Sp.map_pre]
  exact fiberRestrictionBijective_of_algClosed h p (ha.pull (A.isCart_bc w))
    ((A.isCart_bc w).isCart_lift hf _ e) x hx

public theorem CohomologyTheory.of_geometricFiberExactness [ArtinKit] : CohomologyTheory := by
  constructor
  intro R _ _ _ A ha
  let p := Sp.map (algebraMap ℚ R)
  have : Smooth p :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.smooth_algebraMap.mpr inferInstance)
  apply compatibleCohomology_of_fiberGerms p ha
  exact FiberExactness.fiberGerms fun {T} _ {B} _ hf m _ i x =>
    fiberExactness_of_strictLocalization
      (fiberRestrictionBijective_of_smooth h qbar ha ((B.isCart_bc _).comp hf) m i x.locPt x.strict_loc)

end OAI.NumberTheory.Transcendence.IteratedPeriods.Etale
