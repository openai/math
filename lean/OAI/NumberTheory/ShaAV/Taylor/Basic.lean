module

public import OAI.NumberTheory.ShaAV.Taylor.Coeff
public import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.MvPowerSeries.Inverse

set_option backward.isDefEq.respectTransparency false

/-!
# Basic operations on weighted Taylor rings

This module collects the basic API (`Core`, `Index`, `Coeff`) and adds
units/locality, change of coefficients (`map`), and projection to smaller
packets (`restrict`). The rings allow zero weights, but positive weights are
required for nilpotence results. As in `Coeff`, part of this API follows
`Mathlib.RingTheory.MvPowerSeries.Basic` (by Johan Commelin and Kenny Lau,
Copyright (c) 2019 Johan Commelin, Apache 2.0); some lemma names and statements
are adapted.
-/

public section
noncomputable section
namespace SAV.Taylor

open Function

variable {σ : Type*} {w w' : σ → ℕ} {n n' : ℕ}
variable {R S T A : Type*} [CommRing R] [CommRing S] [CommRing T] [CommSemiring A]

section Units

theorem isUnit_iff_constantCoeff {x : Taylor w n R} :
    IsUnit x ↔ IsUnit x.constantCoeff := by
  refine ⟨fun h ↦ h.map constantCoeff, ?_⟩
  induction x using induction_on
  rw [constantCoeff_cut, ← MvPowerSeries.isUnit_iff_constantCoeff]
  exact fun h ↦ h.map _

instance : IsLocalHom (constantCoeff (w := w) (n := n) (R := R)) :=
  ⟨fun _ ↦ isUnit_iff_constantCoeff.mpr⟩

instance : IsLocalHom (cut (R := R) w n) where
  map_nonunit _ := by
    rw [isUnit_iff_constantCoeff, constantCoeff_cut]
    exact MvPowerSeries.isUnit_iff_constantCoeff.mpr

instance [IsLocalRing R] : IsLocalRing (Taylor w n R) := by
  refine .of_isUnit_or_isUnit_one_sub_self fun x ↦ ?_
  rw [isUnit_iff_constantCoeff, isUnit_iff_constantCoeff (x := 1 - x), map_sub, map_one]
  exact IsLocalRing.isUnit_or_isUnit_one_sub_self _

theorem pow_eq_zero (hw : ∀ i, 0 < w i) {x : Taylor w n R}
    (hx : x.constantCoeff = 0) {k : ℕ} (hk : n < k) : x ^ k = 0 := by
  induction x using induction_on with
  | cut f =>
    rw [constantCoeff_cut] at hx
    rw [← map_pow, cut_eq_zero_iff]
    intro d hd
    apply MvPowerSeries.coeff_eq_zero_of_constantCoeff_nilpotent (m := 1) (by rwa [pow_one])
    rw [Nat.add_comm]
    exact ((degree_le_weight hw d).trans hd).trans_lt hk

end Units

section Lift

/-- Descend a ring homomorphism annihilating the tail ideal. -/
def lift (φ : MvPowerSeries σ R →+* S)
    (h : ∀ f, cut w n f = 0 → φ f = 0) :
    Taylor w n R →+* S where
  toFun x := φ x.toSeries
  map_one' := by
    rw [← map_one φ, ← sub_eq_zero, ← map_sub]
    exact h _ (by simp)
  map_mul' x y := by
    rw [← map_mul φ, ← sub_eq_zero, ← map_sub]
    exact h _ (by simp)
  map_zero' := by simp
  map_add' _ _ := by simp

@[simp]
theorem lift_cut (φ : MvPowerSeries σ R →+* S) (h : ∀ f, cut w n f = 0 → φ f = 0)
    (f : MvPowerSeries σ R) : lift φ h (cut w n f) = φ f := by
  change φ (cut w n f).toSeries = _
  rw [← sub_eq_zero, ← map_sub]
  exact h _ (by simp)

end Lift

section Map

variable (φ : R →+* S)

/-- Apply a ring homomorphism coefficientwise. -/
def map : Taylor w n R →+* Taylor w n S :=
  lift ((cut w n).toRingHom.comp (MvPowerSeries.map φ)) (by
    intro f h
    change cut w n (MvPowerSeries.map φ f) = 0
    rw [cut_eq_zero_iff] at h ⊢
    intro d hd
    rw [MvPowerSeries.coeff_map, h d hd, map_zero])

@[simp]
theorem map_cut (f : MvPowerSeries σ R) :
    map φ (cut w n f) = cut w n (MvPowerSeries.map φ f) := by
  rw [map, lift_cut]; rfl

@[simp]
theorem coeff_map (d : σ →₀ ℕ) (x : Taylor w n R) :
    coeff d (map φ x) = φ (x.coeff d) := by
  induction x using induction_on
  rw [map_cut, coeff_cut_eq_ite, coeff_cut_eq_ite]
  split
  · rw [MvPowerSeries.coeff_map]
  · rw [map_zero]

@[simp]
theorem constantCoeff_map (x : Taylor w n R) :
    constantCoeff (map φ x) = φ x.constantCoeff := by
  simp only [← coeff_zero_eq_constantCoeff, coeff_map]

theorem toSeries_map (x : Taylor w n R) :
    toSeries (map φ x) = MvPowerSeries.map φ x.toSeries := by
  ext
  rw [coeff_toSeries, coeff_map, MvPowerSeries.coeff_map, coeff_toSeries]

@[simp]
theorem map_C (r : R) : map φ (C r : Taylor w n R) = C (φ r) := by
  rw [← cut_C, map_cut, MvPowerSeries.map_C, cut_C]

@[simp]
theorem map_X (i : σ) : map φ (X i : Taylor w n R) = X i := by
  rw [← cut_X, map_cut, MvPowerSeries.map_X, cut_X]

@[simp]
theorem map_monomial (d : σ →₀ ℕ) (r : R) :
    map φ (monomial d r : Taylor w n R) = monomial d (φ r) := by
  rw [← cut_monomial, map_cut, MvPowerSeries.map_monomial, cut_monomial]

@[simp]
theorem map_id : map (w := w) (n := n) (RingHom.id R) = RingHom.id _ := by
  apply RingHom.ext
  intro x
  ext
  simp

theorem map_map (ψ : S →+* T) (x : Taylor w n R) :
    map ψ (map φ x) = map (ψ.comp φ) x := by
  ext
  simp

theorem map_comp (ψ : S →+* T) :
    map (w := w) (n := n) (ψ.comp φ) = (map ψ).comp (map φ) :=
  RingHom.ext fun _ ↦ (map_map ..).symm

variable {φ}

theorem map_injective (hφ : Injective φ) : Injective (map (w := w) (n := n) φ) := by
  intro x y h
  ext
  apply hφ
  rw [← coeff_map, ← coeff_map, h]

instance [IsLocalHom φ] : IsLocalHom (map (w := w) (n := n) φ) where
  map_nonunit x := by
    rw [isUnit_iff_constantCoeff, constantCoeff_map, isUnit_iff_constantCoeff (x := x)]
    exact IsLocalHom.map_nonunit (f := φ) _

theorem mem_range_map {x : Taylor w n S} :
    x ∈ Set.range (map φ) ↔ ∀ d, x.coeff d ∈ Set.range φ := by
  constructor
  · rintro ⟨y, rfl⟩ d
    exact ⟨_, (coeff_map φ d y).symm⟩
  · intro h
    choose f hf using h
    refine ⟨cut w n f, ?_⟩
    ext d hd
    rw [coeff_map, coeff_cut hd]
    exact hf d

theorem map_surjective (hφ : Surjective φ) : Surjective (map (w := w) (n := n) φ) :=
  fun _ ↦ mem_range_map.mpr fun _ ↦ hφ _

variable [Algebra A R] [Algebra A S]

/-- Coefficient change as an algebra homomorphism. -/
def mapAlgHom (φ : R →ₐ[A] S) : Taylor w n R →ₐ[A] Taylor w n S where
  toRingHom := map φ.toRingHom
  commutes' r := by
    rw [algebraMap_apply, algebraMap_apply]
    change map φ.toRingHom (C _) = _
    rw [map_C]
    exact congrArg C (φ.commutes r)

@[simp]
theorem mapAlgHom_apply (φ : R →ₐ[A] S) (x : Taylor w n R) :
    mapAlgHom φ x = map φ.toRingHom x := by exact Eq.refl _

end Map

section Restrict

variable (h : ∀ d : σ →₀ ℕ, d.weight w' ≤ n' → d.weight w ≤ n)

/-- Project to a smaller packet. -/
def restrict : Taylor w n R →ₐ[R] Taylor w' n' R where
  toRingHom := lift (cut w' n').toRingHom (by
    intro f hf
    change cut w' n' f = 0
    rw [cut_eq_zero_iff] at hf ⊢
    exact fun d hd ↦ hf d (h d hd))
  commutes' r := by
    change lift _ _ (algebraMap _ _ r) = _
    rw [← (cut w n).commutes, lift_cut]
    exact (cut w' n').commutes r

@[simp]
theorem restrict_cut (f : MvPowerSeries σ R) :
    restrict h (cut w n f) = cut w' n' f := by
  simp [restrict]

theorem restrict_surjective : Surjective (restrict (R := R) h) := by
  intro y
  induction y using induction_on
  exact ⟨_, restrict_cut h _⟩

@[simp]
theorem coeff_restrict {d : σ →₀ ℕ} (hd : d.weight w' ≤ n') (x : Taylor w n R) :
    coeff d (restrict h x) = x.coeff d := by
  induction x using induction_on
  rw [restrict_cut, coeff_cut hd, coeff_cut (h d hd)]

@[simp]
theorem constantCoeff_restrict (x : Taylor w n R) :
    constantCoeff (restrict h x) = x.constantCoeff := by
  induction x using induction_on
  rw [restrict_cut, constantCoeff_cut, constantCoeff_cut]

instance : IsLocalHom (restrict (R := R) h) where
  map_nonunit x := by
    rw [isUnit_iff_constantCoeff, constantCoeff_restrict]
    exact isUnit_iff_constantCoeff.mpr

@[simp]
theorem restrict_C (r : R) : restrict h (C r) = C r :=
  (restrict h).commutes r

@[simp]
theorem restrict_monomial (d : σ →₀ ℕ) (r : R) :
    restrict h (monomial d r) = monomial d r := by
  rw [← cut_monomial, restrict_cut, cut_monomial]

@[simp]
theorem restrict_X (i : σ) : restrict (R := R) h (X i) = X i := by
  rw [← cut_X, restrict_cut, cut_X]

theorem map_restrict (φ : R →+* S) (x : Taylor w n R) :
    map φ (restrict h x) = restrict h (map φ x) := by
  induction x using induction_on
  rw [restrict_cut, map_cut, map_cut, restrict_cut]

end Restrict

end SAV.Taylor
