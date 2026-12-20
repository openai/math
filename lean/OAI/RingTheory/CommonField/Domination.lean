module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.RingTheory.LocalRing.Basic

/-!
# Domination and localization in a field

`DominatedBy R S` expresses that the inclusion `R ≤ S` reflects units.
For local rings this is the usual domination relation. `LocalizationOf A R`
says that every element of `R` has a denominator in `A` that is a unit in `R`.

`PreservesLocalizations A B` requires each local ring obtained by localizing
`B` to be a localization of `A`. This is the stalk property of the inclusions
arising from overlaps of affine charts.
-/

@[expose] public section

namespace OAI.RingTheory.CommonField

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- A unit in an ambient subalgebra. -/
structure UnitIn (R : Subalgebra k K) (x : K) : Prop where
  mem : x ∈ R
  inv_mem : x⁻¹ ∈ R
  ne_zero : x ≠ 0

/-- `DominatedBy R S`: the inclusion reflects units (for local rings, `S` dominates `R`). -/
structure DominatedBy (R S : Subalgebra k K) : Prop where
  le : R ≤ S
  reflects_units : ∀ x ∈ R, UnitIn S x → UnitIn R x

/-- `R` is a localization of `A` (at some multiplicative set). -/
structure LocalizationOf (A R : Subalgebra k K) : Prop where
  le : A ≤ R
  exists_denominator : ∀ x ∈ R, ∃ d ∈ A, UnitIn R d ∧ d * x ∈ A

/-- `A ≤ B` induces isomorphisms on local rings. Used for affine open overlaps.
This only asserts the stalk condition, not literally an open immersion. -/
structure PreservesLocalizations (A B : Subalgebra k K) : Prop where
  le : A ≤ B
  localization : ∀ (R : Subalgebra k K) [IsLocalRing R], LocalizationOf B R → LocalizationOf A R

variable {A B R S T : Subalgebra k K} {x y : K}

namespace UnitIn

lemma one (R : Subalgebra k K) : UnitIn R 1 :=
  ⟨one_mem _, by rw [inv_one]; exact one_mem _, one_ne_zero⟩

lemma mul (hx : UnitIn R x) (hy : UnitIn R y) : UnitIn R (x * y) :=
  ⟨mul_mem hx.mem hy.mem, by rw [mul_inv_rev]; exact mul_mem hy.inv_mem hx.inv_mem,
    mul_ne_zero hx.ne_zero hy.ne_zero⟩

lemma inv (hx : UnitIn R x) : UnitIn R x⁻¹ :=
  ⟨hx.inv_mem, by rw [inv_inv]; exact hx.mem, inv_ne_zero hx.ne_zero⟩

lemma div (hx : UnitIn R x) (hy : UnitIn R y) : UnitIn R (x / y) := by
  rw [div_eq_mul_inv]
  exact hx.mul hy.inv

lemma pow (hx : UnitIn R x) (n : ℕ) : UnitIn R (x ^ n) :=
  ⟨pow_mem hx.mem _, by rw [← inv_pow]; exact pow_mem hx.inv_mem _, pow_ne_zero _ hx.ne_zero⟩

lemma mono (hx : UnitIn R x) (h : R ≤ S) : UnitIn S x :=
  ⟨h hx.mem, h hx.inv_mem, hx.ne_zero⟩

lemma mul_mem_iff (hx : UnitIn R x) : x * y ∈ R ↔ y ∈ R :=
  ⟨fun h ↦ by rw [← inv_mul_cancel_left₀ hx.ne_zero y]; exact mul_mem hx.inv_mem h, mul_mem hx.mem⟩

lemma isUnit (hx : UnitIn R x) : IsUnit (⟨x, hx.mem⟩ : R) :=
  isUnit_iff_exists_inv.mpr ⟨⟨_, hx.inv_mem⟩, Subtype.ext (mul_inv_cancel₀ hx.ne_zero)⟩

lemma coe_iff {x : R} : UnitIn R (x : K) ↔ IsUnit x := by
  refine ⟨fun h ↦ h.isUnit, fun h ↦ ?_⟩
  obtain ⟨y, hy⟩ := isUnit_iff_exists_inv.mp h
  refine ⟨x.prop, ?_, fun hx ↦ h.ne_zero (Subtype.ext hx)⟩
  rw [inv_eq_of_mul_eq_one_right (show (x : K) * y = 1 from congrArg Subtype.val hy)]
  exact y.prop

end UnitIn

namespace DominatedBy

lemma refl (R : Subalgebra k K) : DominatedBy R R :=
  ⟨le_rfl, fun _ _ ↦ id⟩

lemma trans (h : DominatedBy R S) (g : DominatedBy S T) : DominatedBy R T :=
  ⟨h.le.trans g.le, fun x hx hu ↦ h.reflects_units x hx (g.reflects_units x (h.le hx) hu)⟩

lemma isLocalHom (h : DominatedBy R S) : IsLocalHom (Subalgebra.inclusion h.le) := by
  constructor
  intro x hx
  exact UnitIn.coe_iff.mp (h.reflects_units x x.prop (UnitIn.coe_iff.mpr hx))

lemma of_isLocalHom (h : R ≤ S) (h' : IsLocalHom (Subalgebra.inclusion h)) :
    DominatedBy R S := by
  refine ⟨h, fun x hx hu ↦ UnitIn.coe_iff.mpr
    (IsUnit.of_map (Subalgebra.inclusion h) (⟨x, hx⟩ : R) ?_)⟩
  exact UnitIn.coe_iff.mp hu

end DominatedBy

lemma local_of_algHom {P Q : Type*} [CommRing P] [CommRing Q]
    [Algebra k P] [Algebra k Q] [Nontrivial P] [IsLocalRing Q]
    (f : P →ₐ[k] Q) (hf : IsLocalHom f) :
    IsLocalRing P := by
  constructor
  intro a b hab
  rw [← isUnit_map_iff f, ← isUnit_map_iff f b]
  exact IsLocalRing.isUnit_or_isUnit_of_add_one (by rw [← map_add, hab, map_one])

lemma DominatedBy.isLocalRing (h : DominatedBy R S) [IsLocalRing S] : IsLocalRing R :=
  local_of_algHom _ h.isLocalHom

namespace LocalizationOf

lemma refl (A : Subalgebra k K) : LocalizationOf A A :=
  ⟨le_rfl, fun _ hx ↦ ⟨1, one_mem _, UnitIn.one _, mul_mem (one_mem _) hx⟩⟩

lemma trans (h : LocalizationOf A B) (g : LocalizationOf B R) : LocalizationOf A R := by
  refine ⟨h.le.trans g.le, fun x hx ↦ ?_⟩
  obtain ⟨d, hd, hdu, hdx⟩ := g.exists_denominator x hx
  obtain ⟨a, ha, hau, had⟩ := h.exists_denominator _ hd
  obtain ⟨b, hb, hbu, hbdx⟩ := h.exists_denominator _ hdx
  refine ⟨b * (a * d), mul_mem hb had, (hbu.mono g.le).mul ((hau.mono g.le).mul hdu), ?_⟩
  rw [mul_left_comm b a d, mul_assoc, mul_assoc]
  exact mul_mem ha hbdx

lemma mono_left (h : LocalizationOf A R) (hAB : A ≤ B) (hBR : B ≤ R) : LocalizationOf B R := by
  refine ⟨hBR, fun x hx ↦ ?_⟩
  obtain ⟨d, hd, hdu, hdx⟩ := h.exists_denominator x hx
  exact ⟨d, hAB hd, hdu, hAB hdx⟩

lemma le_of_units (h : LocalizationOf A R) (hAS : A ≤ S)
    (hunit : ∀ d ∈ A, UnitIn R d → UnitIn S d) : R ≤ S := by
  intro x hx
  obtain ⟨d, hd, hdu, hdx⟩ := h.exists_denominator x hx
  exact (hunit d hd hdu).mul_mem_iff.mp (hAS hdx)

lemma minimal (h : LocalizationOf A R) (hAS : A ≤ S) (hSR : DominatedBy S R) : R ≤ S :=
  h.le_of_units hAS (fun x hx ↦ hSR.reflects_units x (hAS hx))

lemma preservesLocalizations (h : LocalizationOf A B) : PreservesLocalizations A B :=
  ⟨h.le, fun _ _ g ↦ h.trans g⟩

end LocalizationOf

lemma PreservesLocalizations.refl (A : Subalgebra k K) : PreservesLocalizations A A :=
  (LocalizationOf.refl A).preservesLocalizations

lemma PreservesLocalizations.trans (h : PreservesLocalizations A B)
    (g : PreservesLocalizations B R) : PreservesLocalizations A R :=
  ⟨h.le.trans g.le, fun S _ hS ↦ h.localization S (g.localization S hS)⟩

section Extension

variable {L : Type*} [Field L] [Algebra k L]
variable {C D : Subalgebra k L}

/-- Unit test upon contraction from a larger field. -/
lemma unitIn_comap (f : K →ₐ[k] L) : UnitIn (C.comap f) x ↔ UnitIn C (f x) := by
  constructor
  · rintro ⟨h, hi, h0⟩
    exact ⟨h, (map_inv₀ f x) ▸ hi, (map_ne_zero f).mpr h0⟩
  · rintro ⟨h, hi, h0⟩
    exact ⟨h, show f x⁻¹ ∈ C from (map_inv₀ f x).symm ▸ hi,
      fun hx ↦ h0 (by rw [hx, map_zero])⟩

lemma DominatedBy.comap (h : DominatedBy C D) (f : K →ₐ[k] L) :
    DominatedBy (C.comap f) (D.comap f) :=
  ⟨fun _ hx ↦ h.le hx, fun x hx hu ↦
    (unitIn_comap f).mpr (h.reflects_units (f x) hx ((unitIn_comap f).mp hu))⟩

/-- Inclusion from the preimage subalgebra to the original one. -/
def comapHom (f : K →ₐ[k] L) (C : Subalgebra k L) : C.comap f →ₐ[k] C :=
  (f.comp (C.comap f).val).codRestrict _ (fun x ↦ x.prop)

lemma coe_comapHom (f : K →ₐ[k] L) (x : C.comap f) :
    (comapHom f C x : L) = f x := rfl

lemma comapHom_isLocalHom (f : K →ₐ[k] L) (C : Subalgebra k L) :
    IsLocalHom (comapHom f C) :=
  ⟨fun _ hx ↦ UnitIn.coe_iff.mp ((unitIn_comap f).mpr (UnitIn.coe_iff.mpr hx))⟩

lemma isLocalRing_comap (f : K →ₐ[k] L) (C : Subalgebra k L) [IsLocalRing C] :
    IsLocalRing (C.comap f) :=
  local_of_algHom _ (comapHom_isLocalHom f C)

lemma UnitIn.map (hx : UnitIn A x) (f : K →ₐ[k] L) (h : A ≤ C.comap f) :
    UnitIn C (f x) :=
  (unitIn_comap f).mp (hx.mono h)

end Extension

end OAI.RingTheory.CommonField
