module

public import OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization.Neighborhoods
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.SmoothSpec
public import OAI.NumberTheory.Transcendence.Deep.PBC.Constant
public import OAI.NumberTheory.Transcendence.Deep.Et.Adic
import OAI.NumberTheory.Transcendence.Deep.PBC.AIC
import Mathlib.RingTheory.Valuation.Integral

/-!
# Étale specialization inputs

For smooth schemes over the valuation ring, model-to-generic
is an isomorphism; for proper schemes, model-to-special
is an isomorphism (finite and ℓ-adic). This file repackages
results from OAI.NumberTheory.Transcendence Deep.
-/

public section

open AlgebraicGeometry CategoryTheory
open Function (Injective Surjective Bijective)

namespace OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization
variable {R k σ : Type} [CommRing R] [Field k] [Field σ]
  {j : R →+* k} {w : R →+* σ} {p n : ℕ}

namespace IsVal
open Deep
variable (hj : IsVal p j)
include hj

lemma domain : IsDomain R := hj.inj.isDomain j

lemma fraction : letI := j.toAlgebra; IsFractionRing R k := by
  let := j.toAlgebra
  refine isFractionRing_of_exists_eq_algebraMap_or_inv_eq_algebraMap_of_injective
    (fun x => ?_) hj.inj
  rcases hj.val x with ⟨a,e⟩|⟨a,e⟩
  · exact ⟨a, .inl e.symm⟩
  · exact ⟨a, .inr e.symm⟩

lemma valuation [IsDomain R] : ValuationRing R := by
  let := j.toAlgebra
  have := hj.fraction
  exact (ValuationRing.iff_isInteger_or_isInteger R k).mpr hj.val

lemma localRing : IsLocalRing R := by
  have := hj.domain
  have := hj.valuation
  infer_instance

private lemma aic : IsAIC R := by
  let := j.toAlgebra
  have := hj.domain
  have := hj.fraction
  have := hj.valuation
  -- As in Deep.ProjectiveLine.SmoothGeneric.
  have hv : (ValuationRing.valuation R k).Integers R :=
    ⟨hj.inj, fun x => (ValuationRing.mem_integer_iff ..).mpr ⟨x, rfl⟩,
     fun _ => (ValuationRing.mem_integer_iff ..).mp⟩
  have := hv.isIntegrallyClosed
  exact IsAIC.of_isIntegrallyClosedIn ((IsAIC.iff_isAlgClosed k).mpr hj.closed)

lemma residueField [IsLocalRing R] : IsAlgClosed (IsLocalRing.ResidueField R) :=
  hj.aic.residueField

lemma strict : StrictHenselian R := by
  have := hj.localRing
  have := hj.aic.henselianLocalRing
  have := hj.residueField
  exact ⟨inferInstance⟩

lemma residue_zero (w : R →+* σ) [IsLocalHom w] : (p : σ) = 0 := by
  rw [← map_natCast w p]
  exact not_ne_iff.mp (mt isUnit_iff_ne_zero.mpr <|
    mt (isUnit_map_iff w _).mp hj.nonunit)

lemma unit [Fact p.Prime] (hn : ¬ p ∣ n) : IsUnit (n : R) := by
  have := hj.localRing
  have h := (Fact.out (p := p.Prime)).coprime_iff_not_dvd.mpr hn
  obtain ⟨a,b,e⟩ : IsCoprime (p : R) (n : R) := by
    simpa using h.isCoprime.map (Int.castRingHom R)
  exact isUnit_of_mul_isUnit_right
    ((IsLocalRing.isUnit_or_isUnit_of_add_one e).resolve_left
      (fun u => hj.nonunit (isUnit_of_mul_isUnit_right u)))

lemma local_of_zero (w : R →+* σ) (hw : (p : σ) = 0) : IsLocalHom w := by
  refine ⟨fun x u => ?_⟩
  by_contra h
  obtain ⟨m,d⟩ := hj.radical x h
  have := map_dvd w d
  rw [map_natCast, hw, zero_dvd_iff, map_pow] at this
  exact (u.pow m).ne_zero this

end IsVal

lemma nz (h : ¬ p ∣ n) : NeZero n :=
  ⟨fun e => h (e ▸ dvd_zero _)⟩

variable {l : ℕ} [Fact l.Prime]

lemma nDVD [Fact p.Prime] (hl : l ≠ p) (a : ℕ) : ¬ p ∣ l^a :=
  fun h => hl (((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp
    ((Fact.out (p := p.Prime)).dvd_of_dvd_pow h)).symm)

namespace IsVal
variable (hj : IsVal p j) {X Y : Scheme.{0}} {f : X ⟶ Sp R} {u : Y ⟶ X}
include hj

section
variable [Smooth f] [SmoothGeneric] [Fact p.Prime]
  {g : Y ⟶ Sp k} (sq : IsPullback u g f (Sp.map j))
include sq

lemma generic (hn : ¬ p ∣ n) : (Et.pull (ZMod n) u).Qiso := by
  let := j.toAlgebra
  have := hj.domain
  have := hj.valuation
  have := hj.fraction
  have := hj.closed
  exact SmoothGeneric.qiso sq (hj.unit hn)

lemma genericQ (hl : l ≠ p) (i : ℤ) : Bijective (Et.pullQ l i u) :=
  (Et.pullTower l i u).rat_bijective (fun a => hj.generic sq (nDVD hl a) i)

end

variable [IsProper f] [EtProperBaseChange.{0}] [IsAlgClosed σ] [IsLocalHom w]
  {g : Y ⟶ Sp σ} (sq : IsPullback u g f (Sp.map w))
include sq

lemma special (n : ℕ) [NeZero n] : (Et.pull (ZMod n) u).Qiso := by
  have := hj.strict
  exact EtProperBaseChange.qiso sq (isStrictCenter_closedPoint R)
    (isStrictCenter_field default) (spMap_field_closed w _)
    isOfFinAddOrder_of_finite

lemma specialQ (l : ℕ) [Fact l.Prime] (i : ℤ) : Bijective (Et.pullQ l i u) :=
  (Et.pullTower l i u).rat_bijective (fun a => hj.special sq (l^a) i)

end IsVal
end OAI.NumberTheory.Transcendence.PeriodRelations.FinitePlaces.EtaleRealization
