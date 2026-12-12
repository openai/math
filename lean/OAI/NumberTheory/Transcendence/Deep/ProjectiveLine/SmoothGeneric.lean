module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.SmoothSpec
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.AcyclicSmooth
import OAI.NumberTheory.Transcendence.Deep.PBC.AIC
import OAI.NumberTheory.Transcendence.Deep.PBC.Defect
import Mathlib.RingTheory.Valuation.Integral

/-!
# Smooth base change to the generic point

The generic point of a valuation ring with algebraically closed fraction
field is acyclic for constant coefficients, by computing after localization
at each point. We now apply stability of acyclicity under smooth base
change to prove `SmoothGeneric`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

variable {R K : Type} [CommRing R] [Field K]

private lemma unit_of_center {T : Scheme.{0}} (p : Sp K ⟶ T)
    (hp : IsStrictCenter (p default)) {s : Γ(T, ⊤)} (hs : IsUnit (p.appTop s)) : IsUnit s := by
  have h : p default ∈ T.basicOpen s := by
    change default ∈ p ⁻¹ᵁ T.basicOpen s
    rw [Scheme.Hom.preimage_basicOpen_top, Scheme.basicOpen_of_isUnit _ hs]
    trivial
  apply T.toRingedSpace.isUnit_of_isUnit_germ ⊤ s
  intro t _
  exact (T.mem_basicOpen s t trivial).mp
    ((hp.specializes t).mem_open (T.basicOpen s).isOpen h)

private lemma mono_loc (M : Submonoid R) (A : Type) [CommRing A] [Algebra R A]
    [IsLocalization M A] : Mono (Sp.map (algebraMap R A)) := by
  constructor
  intro X u v e
  apply Sp.adj.injective
  apply IsLocalization.ringHom_ext M
  ext x
  rw [RingHom.comp_apply, RingHom.comp_apply, ← Sp.adj_comp_map, ← Sp.adj_comp_map, e]

public lemma StrictUniqueLift.localization (M : Submonoid R) (A : Type)
    [CommRing A] [Algebra R A] [IsLocalization M A] :
    StrictUniqueLift (Sp.map (algebraMap R A)) := by
  have := mono_loc M A
  refine ⟨?_, by intro _ _ _ _ _ _ _ w _; exact (cancel_mono _).mp w⟩
  intro K _ T p hp g a w
  have h (m : M) : IsUnit (Sp.adj g m) :=
    unit_of_center p hp (by
      rw [← Sp.adj_comp, ← w, Sp.adj_comp_map]
      exact (IsLocalization.map_units A m).map _)
  let u : T ⟶ Sp A := Sp.adj.symm (IsLocalization.lift h)
  have e : u ≫ Sp.map (algebraMap R A) = g := by
    apply Sp.adj.injective
    ext
    unfold u
    rw [Sp.adj_comp_map, Equiv.apply_symm_apply, IsLocalization.lift_eq]
  exact ⟨u, e, (cancel_mono (Sp.map (algebraMap R A))).mp (by rw [Category.assoc, e, w])⟩

open IsLocalRing

private lemma strict_aic [IsLocalRing R] (h : Deep.IsAIC R) : StrictHenselian R := by
  have := h.residueField
  have := h.henselianLocalRing
  exact ⟨inferInstance⟩

variable [IsDomain R] [IsIntegrallyClosed R]
variable (K) [Algebra R K] [IsFractionRing R K] [IsAlgClosed K]

omit [IsDomain R] in
include K in
private lemma aic : Deep.IsAIC R :=
  Deep.IsAIC.of_isIntegrallyClosedIn ((Deep.IsAIC.iff_isAlgClosed K).mpr inferInstance)

universe u

/-- Acyclicity of the generic point inclusion for a normal domain
whose fraction field is algebraically closed. -/
public lemma Et.acyclic_fraction [EtLocalBC.{u}] (A : Type u) [AddCommGroup A] :
    Et.Acyclic A (Sp.map (algebraMap R K)) := by
  apply Et.acyclic_of_center
  intro p
  change PrimeSpectrum R at p
  let M := p.asIdeal.primeCompl
  let B := Localization.AtPrime p.asIdeal
  have := strict_aic ((aic K).localization M B)
  have := mono_loc M B
  have := StrictUniqueLift.localization M B
  have h (m : M) : IsUnit (algebraMap R K m) :=
    IsLocalization.map_units K
      (⟨m, p.asIdeal.primeCompl_le_nonZeroDivisors m.property⟩ : nonZeroDivisors R)
  have sq : IsPullback (𝟙 _) (Sp.map (IsLocalization.lift h))
      (Sp.map (algebraMap R K)) (Sp.map (algebraMap R B)) := by
    refine .of_horiz_isIso_mono ⟨?_⟩
    rw [Category.id_comp, ← Sp.map_comp]
    congr 1
    exact RingHom.ext fun _ => (IsLocalization.lift_eq ..).symm
  obtain ⟨x, hx⟩ := OverPoint.center_surjective (X := Sp B) (closedPoint B)
  refine ⟨x.push (Sp.map (algebraMap R B)), ?_, (Et.acyclicAt_sul A sq x).mp ?_⟩
  · rw [OverPoint.center_push, hx]
    exact PrimeSpectrum.ext (IsLocalization.AtPrime.under_maximalIdeal B p.asIdeal)
  · rw [Et.acyclicAt_strict A (hx.symm ▸ isStrictCenter_closedPoint B :
      IsStrictCenter x.center)]
    exact Et.augMap_qiso A (isStrictCenter_field default)

public theorem SmoothGeneric.assemblyStep [EtLocalBC.{0}] [EtLineLocalSurj] :
    SmoothGeneric where
  qiso {R} _ _ _ {K} _ _ _ _ _ _ _ _ _ _ sq {n} hn := by
    have hv : (ValuationRing.valuation R K).Integers R :=
      ⟨IsFractionRing.injective _ _,
       fun x => (ValuationRing.mem_integer_iff ..).mpr ⟨x, rfl⟩,
       fun _ => (ValuationRing.mem_integer_iff ..).mp⟩
    have := hv.isIntegrallyClosed
    have := strict_aic (R := R) (aic K)
    have h : 0 < n :=
      Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    apply Et.qiso_pull_zmod _ h
    intro ℓ hl hd
    have : Fact ℓ.Prime := ⟨hl⟩
    have hℓ : IsUnit (ℓ : R) := isUnit_of_dvd_unit (Nat.cast_dvd_cast hd) hn
    obtain ⟨z⟩ := KummerRoot.nonempty_of_strict hℓ
    exact ((Et.acyclic_fraction K (ZMod ℓ)).smooth z.sp sq.flip).qiso

end OAI.NumberTheory.Transcendence
