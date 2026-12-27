module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import OAI.RingTheory.Flat.RegularElements

/-!
# Principal maximal ideal

In a local ring separated for its maximal ideal, a generator `π` of that ideal gives each nonzero
element a factorization as a unit times a power of `π`. If `π` is regular, the ring is a discrete
valuation ring. In particular a separated local ring flat over a discrete valuation ring is
again a discrete valuation ring if its maximal ideal is extended from the base.

A ring map from the resulting discrete valuation ring is flat if and only if the image
of `π` is regular.
-/

public section

namespace OAI.RingTheory

open IsLocalRing

variable {A B : Type*} [CommRing A] [CommRing B] {π a : A}

theorem AdicCompletion.finiteMultiplicity_of_isHausdorff_span
    [IsHausdorff (Ideal.span {π}) A] (ha : a ≠ 0) :
    FiniteMultiplicity π a := by
  by_contra! h
  apply ha
  apply IsHausdorff.haus' (I := Ideal.span {π})
  intro n
  have hn : π ^ n ∣ a := dvd_trans (pow_dvd_pow π n.le_succ) (h n)
  have hm : a ∈ Ideal.span {π} ^ n := by
    rwa [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  simpa [SModEq.sub_mem] using hm

namespace LocalRing

variable [IsLocalRing A]

/-- A regular element generating the maximal ideal. No separation is assumed. -/
class IsRegularMaximalIdealGenerator (π : A) : Prop where
  maximalIdeal_eq_span : maximalIdeal A = Ideal.span {π}
  isRegular : IsRegular π

theorem isLocalHom_iff_of_maximalIdeal_eq_span [IsLocalRing B]
    (hπ : maximalIdeal A = Ideal.span {π}) (f : A →+* B) :
    IsLocalHom f ↔ f π ∈ maximalIdeal B := by
  have h := (local_hom_TFAE f).out 1 3 rfl rfl
  rwa [hπ, Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem] at h

/-- If a base scalar generates the maximal ideal in a faithfully flat local
ring, membership of the image of $b$ in the $n$th power of that ideal can
be tested by divisibility in the base. -/
theorem algebraMap_mem_pow_maximalIdeal_iff [Algebra B A] [Module.FaithfullyFlat B A]
    {r : B} (hr : maximalIdeal A = Ideal.span {algebraMap B A r}) {b : B} {n : ℕ} :
    algebraMap B A b ∈ maximalIdeal A ^ n ↔ r ^ n ∣ b := by
  rw [hr, Ideal.span_singleton_pow, Ideal.mem_span_singleton, ← map_pow, Flat.algebraMap_dvd_iff]

variable [IsHausdorff (maximalIdeal A) A]

theorem exists_associated_pow_of_maximalIdeal_eq_span
    (hπ : maximalIdeal A = Ideal.span {π}) (ha : a ≠ 0) :
    ∃ n : ℕ, Associated (π ^ n) a := by
  have : IsHausdorff (Ideal.span {π}) A := hπ ▸ inferInstanceAs (IsHausdorff (maximalIdeal A) A)
  have h := AdicCompletion.finiteMultiplicity_of_isHausdorff_span (π := π) ha
  obtain ⟨c, hc, hu⟩ := h.exists_eq_pow_mul_and_not_dvd
  rw [← Ideal.mem_span_singleton, ← hπ] at hu
  have hu' : IsUnit c := of_not_not hu
  exact ⟨_, hu'.unit, hc.symm⟩

lemma isDomain_of_maximalIdeal_eq_span
    (hπ : maximalIdeal A = Ideal.span {π})
    (hr : IsRegular π) : IsDomain A := by
  have : NoZeroDivisors A := by
    constructor
    intro x y h
    by_cases hx : x = 0
    · exact .inl hx
    obtain ⟨n, u, rfl⟩ := exists_associated_pow_of_maximalIdeal_eq_span hπ hx
    exact .inr (((hr.pow n).mul u.isUnit.isRegular).1 (h.trans (mul_zero _).symm))
  exact NoZeroDivisors.to_isDomain _

lemma isDiscreteValuationRing_of_maximalIdeal_eq_span
    (hπ : maximalIdeal A = Ideal.span {π})
    (hr : IsRegular π) :
    letI := isDomain_of_maximalIdeal_eq_span hπ hr
    IsDiscreteValuationRing A := by
  let := isDomain_of_maximalIdeal_eq_span hπ hr
  exact IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    ⟨π, IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal π hr.ne_zero hπ,
      exists_associated_pow_of_maximalIdeal_eq_span hπ⟩

lemma flat_iff_regular_of_maximalIdeal_eq_span
    (hπ : maximalIdeal A = Ideal.span {π})
    (hr : IsRegular π) (f : A →+* B) :
    f.Flat ↔ IsRegular (f π) := by
  refine ⟨fun h ↦ Flat.isRegular_map f h hr, fun hf ↦ ?_⟩
  let := f.toAlgebra
  let := isDomain_of_maximalIdeal_eq_span hπ hr
  let := isDiscreteValuationRing_of_maximalIdeal_eq_span hπ hr
  have : Module.IsTorsionFree A B := by
    constructor
    intro x hx
    obtain ⟨n, u, rfl⟩ := exists_associated_pow_of_maximalIdeal_eq_span hπ hx.ne_zero
    change IsLeftRegular (f _)
    rw [map_mul, map_pow]
    exact ((hf.pow n).mul (u.isUnit.map f).isRegular).1
  exact inferInstanceAs (Module.Flat A B)

/-- Flat ascent of the DVR property when the maximal ideal is extended and
the target is separated in its maximal-ideal-adic topology. -/
theorem isDiscreteValuationRing_of_flat_of_map_maximalIdeal
    [IsDomain B] [IsDiscreteValuationRing B] {f : B →+* A} (hf : f.Flat)
    (h : (maximalIdeal B).map f = maximalIdeal A) :
    ∃ _ : IsDomain A, IsDiscreteValuationRing A := by
  obtain ⟨b, hb⟩ := IsDiscreteValuationRing.exists_irreducible B
  have gen : maximalIdeal A = Ideal.span {f b} := by
    rw [← h, hb.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  have hr := Flat.isRegular_map f hf (isRegular_iff_ne_zero.mpr hb.ne_zero)
  exact ⟨isDomain_of_maximalIdeal_eq_span gen hr,
    isDiscreteValuationRing_of_maximalIdeal_eq_span gen hr⟩

end LocalRing

end OAI.RingTheory

end
