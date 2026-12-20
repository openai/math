module

public import OAI.RingTheory.CommonField.Domination
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.EssentialFiniteness

/-!
# Localizations inside a field

`LocalizationOf.isLocalization` identifies the denominator condition with
localization at the elements of the smaller ring that become units in the larger.
The subalgebra `primeLocalization A p` realizes the localization of `A` at a
prime ideal `p` in the ambient field. A local overring dominates the localization
at its `centerPrime`, with equality if the overring is itself a localization.
-/

@[expose] public section

namespace OAI.RingTheory.CommonField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
variable {A B R S : Subalgebra k K} {x : K}

/-- Algebra structure from a subalgebra inclusion. Not globally installed. -/
abbrev inclusionAlgebra (h : A ≤ R) : Algebra A R :=
  (Subalgebra.inclusion h).toRingHom.toAlgebra

lemma inclusionAlgebra_tower (h : A ≤ R) :
    letI := inclusionAlgebra h
    IsScalarTower k A R :=
  letI := inclusionAlgebra h
  IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)

lemma inclusionAlgebra_tower_right (h : A ≤ R) :
    letI := inclusionAlgebra h
    IsScalarTower A R K :=
  letI := inclusionAlgebra h
  IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)

/-- The elements of the smaller algebra which are units in the larger one. -/
def localizationUnits (h : A ≤ R) : Submonoid A :=
  (IsUnit.submonoid R).comap (Subalgebra.inclusion h)

lemma mem_localizationUnits {x : A} (h : A ≤ R) :
    x ∈ localizationUnits h ↔ UnitIn R (x : K) :=
  (UnitIn.coe_iff (x := Subalgebra.inclusion h x)).symm

lemma isLocalization_inclusion (h : A ≤ R) (M : Submonoid A)
    (hunit : ∀ d ∈ M, UnitIn R (d : K))
    (hden : ∀ x ∈ R, ∃ d ∈ M, (d : K) * x ∈ A) :
    letI := inclusionAlgebra h
    IsLocalization M R := by
  let := inclusionAlgebra h
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · intro d
    exact UnitIn.coe_iff.mp (hunit _ d.prop)
  · intro x
    obtain ⟨d, hd, hdx⟩ := hden x x.prop
    exact ⟨(⟨_, hdx⟩, ⟨d, hd⟩), Subtype.ext (mul_comm (x : K) d)⟩
  · intro x y hxy
    have e : x = y := Subtype.ext (congrArg (fun z : R ↦ (z : K)) hxy)
    exact ⟨1, by rw [e]⟩

lemma LocalizationOf.isLocalization (h : LocalizationOf A R) :
    letI := inclusionAlgebra h.le
    IsLocalization (localizationUnits h.le) R := by
  refine isLocalization_inclusion h.le _ (fun d hd ↦ (mem_localizationUnits _).mp hd) ?_
  intro x hx
  obtain ⟨d, hd, hdu, hdx⟩ := h.exists_denominator x hx
  exact ⟨⟨d, hd⟩, (mem_localizationUnits _).mpr hdu, hdx⟩

lemma LocalizationOf.essFiniteType [Algebra.EssFiniteType k A] (h : LocalizationOf A R) :
    Algebra.EssFiniteType k R := by
  let := inclusionAlgebra h.le
  have := inclusionAlgebra_tower h.le
  have := h.isLocalization
  have := Algebra.EssFiniteType.of_isLocalization R (localizationUnits h.le)
  exact Algebra.EssFiniteType.comp k A R

lemma LocalizationOf.of_isLocalization (h : A ≤ R) (M : Submonoid A)
    (hM : letI := inclusionAlgebra h; IsLocalization M R) : LocalizationOf A R := by
  let := inclusionAlgebra h
  refine ⟨h, fun x hx ↦ ?_⟩
  obtain ⟨⟨a, d⟩, e⟩ := IsLocalization.surj M (⟨x, hx⟩ : R)
  have e' : x * (d.val : K) = a := congrArg (fun z : R ↦ (z : K)) e
  exact ⟨d.val, d.val.prop, UnitIn.coe_iff.mpr (IsLocalization.map_units R d),
    by rw [mul_comm, e']; exact a.prop⟩

/-- Denominator subalgebra. If `M` contains zero this will be the entire field;
the localization statements require `0 ∉ M`. -/
def localizedSubalgebra (A : Subalgebra k K) (M : Submonoid A) : Subalgebra k K where
  carrier := {x | ∃ d ∈ M, (d : K) * x ∈ A}
  mul_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a * b, M.mul_mem ha hb, ?_⟩
    change (a : K) * b * (x * y) ∈ A
    rw [mul_mul_mul_comm]
    exact mul_mem hx hy
  add_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a * b, M.mul_mem ha hb, ?_⟩
    change (a : K) * b * (x + y) ∈ A
    rw [mul_add, mul_assoc, mul_assoc, mul_left_comm (a : K) b x]
    exact add_mem (mul_mem b.prop hx) (mul_mem a.prop hy)
  algebraMap_mem' c :=
    ⟨1, M.one_mem, mul_mem (one_mem _) (A.algebraMap_mem c)⟩

lemma mem_localizedSubalgebra (M : Submonoid A) :
    x ∈ localizedSubalgebra A M ↔ ∃ d ∈ M, (d : K) * x ∈ A := Iff.rfl

lemma le_localizedSubalgebra (M : Submonoid A) : A ≤ localizedSubalgebra A M :=
  fun _ hx ↦ ⟨1, M.one_mem, mul_mem (one_mem _) hx⟩

lemma isLocalization_localizedSubalgebra (M : Submonoid A) (hM : 0 ∉ M) :
    letI := inclusionAlgebra (le_localizedSubalgebra M)
    IsLocalization M (localizedSubalgebra A M) := by
  refine isLocalization_inclusion _ _ (fun d hd ↦ ?_) (fun _ hx ↦ hx)
  have hd0 : (d : K) ≠ 0 := fun e ↦ hM ((show d = 0 from Subtype.ext e) ▸ hd)
  exact ⟨le_localizedSubalgebra M d.prop, ⟨d, hd, by rw [mul_inv_cancel₀ hd0]; exact one_mem _⟩, hd0⟩

lemma localizationOf_localizedSubalgebra (M : Submonoid A) (hM : 0 ∉ M) :
    LocalizationOf A (localizedSubalgebra A M) :=
  LocalizationOf.of_isLocalization _ _ (isLocalization_localizedSubalgebra M hM)

section Prime

/-- The localization at a prime in the ambient field. -/
def primeLocalization (A : Subalgebra k K) (p : Ideal A) [p.IsPrime] : Subalgebra k K :=
  localizedSubalgebra A p.primeCompl

variable (p : Ideal A) [p.IsPrime]

lemma mem_primeLocalization :
    x ∈ primeLocalization A p ↔ ∃ d : A, d ∉ p ∧ (d : K) * x ∈ A := Iff.rfl

lemma le_primeLocalization : A ≤ primeLocalization A p :=
  le_localizedSubalgebra p.primeCompl

lemma isLocalization_primeLocalization :
    letI := inclusionAlgebra (le_primeLocalization p)
    IsLocalization.AtPrime (primeLocalization A p) p :=
  isLocalization_localizedSubalgebra p.primeCompl (fun h ↦ h p.zero_mem)

lemma localizationOf_primeLocalization : LocalizationOf A (primeLocalization A p) :=
  LocalizationOf.of_isLocalization _ _ (isLocalization_primeLocalization p)

instance : IsLocalRing (primeLocalization A p) :=
  letI := inclusionAlgebra (le_primeLocalization p)
  have := isLocalization_primeLocalization p
  IsLocalization.AtPrime.isLocalRing _ p

lemma unitIn_primeLocalization (x : A) :
    UnitIn (primeLocalization A p) (x : K) ↔ x ∉ p := by
  let := inclusionAlgebra (le_primeLocalization p)
  have := isLocalization_primeLocalization p
  exact UnitIn.coe_iff.trans (IsLocalization.AtPrime.isUnit_to_map_iff (primeLocalization A p) p x)

/-- Comparison with the usual localization type. -/
noncomputable def primeLocalizationEquiv :
    Localization.AtPrime p ≃ₐ[k] primeLocalization A p :=
  letI := inclusionAlgebra (le_primeLocalization p)
  have := inclusionAlgebra_tower (le_primeLocalization p)
  have := isLocalization_primeLocalization p
  (IsLocalization.algEquiv p.primeCompl _ _).restrictScalars k

lemma primeLocalizationEquiv_algebraMap (x : A) :
    primeLocalizationEquiv p (algebraMap A _ x) = Subalgebra.inclusion (le_primeLocalization p) x :=
  letI := inclusionAlgebra (le_primeLocalization p)
  have := isLocalization_primeLocalization p
  (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p) (primeLocalization A p)).commutes x

end Prime

section Center

variable [IsLocalRing R]

/-- Center of a local overring in the smaller algebra. -/
def centerPrime (h : A ≤ R) : Ideal A :=
  Ideal.comap (Subalgebra.inclusion h) (IsLocalRing.maximalIdeal R)

instance (h : A ≤ R) : (centerPrime h).IsPrime :=
  Ideal.IsPrime.comap _

lemma notMem_centerPrime (h : A ≤ R) (x : A) :
    x ∉ centerPrime h ↔ UnitIn R (x : K) :=
  not_not.trans (UnitIn.coe_iff (x := Subalgebra.inclusion h x)).symm

lemma primeLocalization_center_le (h : A ≤ R) :
    primeLocalization A (centerPrime h) ≤ R :=
  (localizationOf_primeLocalization _).le_of_units h (fun x hx hu ↦
    (notMem_centerPrime h ⟨x, hx⟩).mp ((unitIn_primeLocalization _ _).mp hu))

end Center

lemma LocalizationOf.dominatedBy (h : LocalizationOf A R) (hRS : R ≤ S)
    (hunit : ∀ x ∈ A, UnitIn S x → UnitIn R x) :
    DominatedBy R S := by
  refine ⟨hRS, fun x hx hu ↦ ?_⟩
  obtain ⟨d, -, hdu, hdx⟩ := h.exists_denominator x hx
  have hdxu := hunit _ hdx ((hdu.mono hRS).mul hu)
  simpa only [inv_mul_cancel_left₀ hdu.ne_zero] using hdu.inv.mul hdxu

section Center

variable [IsLocalRing R]

lemma primeLocalization_center_dominatedBy (h : A ≤ R) :
    DominatedBy (primeLocalization A (centerPrime h)) R :=
  (localizationOf_primeLocalization _).dominatedBy (primeLocalization_center_le h) (fun x hx hu ↦
    (unitIn_primeLocalization _ ⟨x, hx⟩).mpr ((notMem_centerPrime h _).mpr hu))

/-- The local overring equals localization at its center iff it's already a localization. -/
lemma LocalizationOf.primeLocalization_center_eq (h : LocalizationOf A R) :
    primeLocalization A (centerPrime h.le) = R :=
  le_antisymm (primeLocalization_center_le h.le)
    (h.minimal (le_primeLocalization _) (primeLocalization_center_dominatedBy h.le))

lemma centerPrime_primeLocalization (p : Ideal A) [p.IsPrime] :
    centerPrime (le_primeLocalization p) = p := by
  ext x
  rw [← not_iff_not, notMem_centerPrime, unitIn_primeLocalization]

lemma LocalizationOf.isLocalization_center (h : LocalizationOf A R) :
    letI := inclusionAlgebra h.le
    IsLocalization.AtPrime R (centerPrime h.le) := by
  let := inclusionAlgebra h.le
  have e : (centerPrime h.le).primeCompl = localizationUnits h.le :=
    SetLike.ext fun x ↦ (notMem_centerPrime h.le x).trans (mem_localizationUnits _).symm
  change IsLocalization (centerPrime h.le).primeCompl R
  rw [e]
  exact h.isLocalization

lemma exists_localizationOf_dominatedBy (h : A ≤ R) :
    ∃ S : Subalgebra k K, IsLocalRing S ∧ LocalizationOf A S ∧ DominatedBy S R :=
  ⟨_, inferInstance, localizationOf_primeLocalization _, primeLocalization_center_dominatedBy h⟩

lemma LocalizationOf.of_minimal (h : A ≤ R)
    (min : ∀ S : Subalgebra k K, [IsLocalRing S] → A ≤ S → DominatedBy S R → R ≤ S) :
    LocalizationOf A R := by
  obtain ⟨S, _, hS, g⟩ := exists_localizationOf_dominatedBy h
  exact (le_antisymm g.le (min S hS.le g)) ▸ hS

end Center

section Map

variable {C : Type*} [CommRing C] [Algebra k C]

/-- A homomorphism extends to a localization once it sends each denominator to a unit. -/
lemma LocalizationOf.exists_extension (h : LocalizationOf A R) (f : A →ₐ[k] C)
    (hf : ∀ x : A, UnitIn R x → IsUnit (f x)) :
    ∃ g : R →ₐ[k] C, ∀ x : A, g (Subalgebra.inclusion h.le x) = f x := by
  let := inclusionAlgebra h.le
  have := inclusionAlgebra_tower h.le
  have := h.isLocalization
  have hu : ∀ x : localizationUnits h.le, IsUnit (f x) :=
    fun x ↦ hf _ ((mem_localizationUnits _).mp x.prop)
  refine ⟨IsLocalization.liftAlgHom hu, fun x ↦ ?_⟩
  exact IsLocalization.lift_eq hu x

lemma LocalizationOf.isLocalHom (h : LocalizationOf A R) (g : R →ₐ[k] C)
    (hu : ∀ x : A, IsUnit (g (Subalgebra.inclusion h.le x)) → UnitIn R x) :
    IsLocalHom g := by
  constructor
  intro x hx
  obtain ⟨d, hd, hdu, hdx⟩ := h.exists_denominator x x.prop
  have hunit : IsUnit (g ((⟨d, h.le hd⟩ : R) * x)) := by
    rw [map_mul]
    exact (hdu.isUnit.map g).mul hx
  have hxu := hdu.inv.mul (hu ⟨_, hdx⟩ hunit)
  exact UnitIn.coe_iff.mp (by simpa only [inv_mul_cancel_left₀ hdu.ne_zero] using hxu)

/-- Any homomorphism to a local ring extends to a local homomorphism on the localization
at the preimage of the maximal ideal. -/
lemma exists_localizationOf_extension [IsLocalRing C] (f : A →ₐ[k] C) :
    ∃ (R : Subalgebra k K) (_ : IsLocalRing R) (h : LocalizationOf A R) (g : R →ₐ[k] C),
      IsLocalHom g ∧ ∀ x : A, g (Subalgebra.inclusion h.le x) = f x := by
  let p := Ideal.comap f (IsLocalRing.maximalIdeal C)
  have : p.IsPrime := Ideal.IsPrime.comap _
  have hu (x : A) : UnitIn (primeLocalization A p) x ↔ IsUnit (f x) :=
    (unitIn_primeLocalization p x).trans not_not
  obtain ⟨g, hg⟩ := (localizationOf_primeLocalization p).exists_extension f (fun x ↦ (hu x).mp)
  refine ⟨_, inferInstance, localizationOf_primeLocalization p, g,
    (localizationOf_primeLocalization p).isLocalHom g ?_, hg⟩
  intro x
  rw [hg]
  exact (hu x).mpr

end Map

section Overlap

lemma PreservesLocalizations.exists_denominator [IsLocalRing R]
    (h : PreservesLocalizations A B) (hBR : B ≤ R) (hx : x ∈ B) :
    ∃ d ∈ A, UnitIn R d ∧ d * x ∈ A := by
  obtain ⟨_, _, hS, g⟩ := exists_localizationOf_dominatedBy hBR
  obtain ⟨d, hd, hu, hm⟩ := (h.localization _ hS).exists_denominator _ (hS.le hx)
  exact ⟨d, hd, hu.mono g.le, hm⟩

lemma PreservesLocalizations.le_of_dominatedBy [IsLocalRing R] (h : PreservesLocalizations A B)
    (hBR : B ≤ R) (hAS : A ≤ S) (hSR : DominatedBy S R) :
    B ≤ S := by
  intro x hx
  obtain ⟨d, hd, hu, hm⟩ := h.exists_denominator hBR hx
  exact (hSR.reflects_units d (hAS hd) hu).mul_mem_iff.mp (hAS hm)

lemma PreservesLocalizations.sup_left (h : PreservesLocalizations A B) (C : Subalgebra k K) :
    PreservesLocalizations (C ⊔ A) (C ⊔ B) := by
  have h' : C ⊔ A ≤ C ⊔ B := sup_le_sup le_rfl h.le
  refine ⟨h', fun R _ g ↦ LocalizationOf.of_minimal (h'.trans g.le) ?_⟩
  intro S _ hS hSR
  refine g.minimal (sup_le (le_sup_left.trans hS) ?_) hSR
  exact h.le_of_dominatedBy (le_sup_right.trans g.le) (le_sup_right.trans hS) hSR

end Overlap

end OAI.RingTheory.CommonField
