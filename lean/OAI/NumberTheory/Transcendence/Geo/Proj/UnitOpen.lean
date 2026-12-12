module

import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import OAI.NumberTheory.Transcendence.Geo.Scheme.Stalk

/-!
# Nonvanishing open for raw sections

`Scheme.unitOpen` is the interior of the set where the value is a unit.
This is useful also when the raw function is not regular but is, for
instance, a regular section of a line bundle.
-/

@[expose] public section

namespace AlgebraicGeometry.Scheme

noncomputable section
open CategoryTheory TopologicalSpace Filter Topology

universe u
variable (X : Scheme.{u}) {Y : Scheme.{u}}

def unitOpen (s : X.Raw) : X.Opens :=
  ⟨interior {x | IsUnit (s x)}, isOpen_interior⟩

variable {X} {x : X} {s : X.Raw} {U : X.Opens}

lemma mem_unitOpen : x ∈ X.unitOpen s ↔ ∀ᶠ y in 𝓝 x, IsUnit (s y) :=
  mem_interior_iff_mem_nhds

lemma isUnit_of_mem_unitOpen (h : x ∈ X.unitOpen s) : IsUnit (s x) :=
  (mem_unitOpen.mp h).self_of_nhds

lemma RegAt.mem_unitOpen (h : X.RegAt x s) :
    x ∈ X.unitOpen s ↔ IsUnit (s x) :=
  ⟨isUnit_of_mem_unitOpen, fun hu => Scheme.mem_unitOpen.mpr (h.eventually_isUnit hu)⟩

lemma le_unitOpen : U ≤ X.unitOpen s ↔ ∀ x ∈ U, IsUnit (s x) :=
  ⟨fun h _ hx => isUnit_of_mem_unitOpen (h hx), fun h _ hx =>
    mem_unitOpen.mpr (mem_of_superset (U.isOpen.mem_nhds hx) (fun y hy => h y hy))⟩

lemma unitOpen_eq_top : X.unitOpen s = ⊤ ↔ IsUnit s := by
  rw [eq_top_iff, le_unitOpen, Pi.isUnit_iff]
  simp

lemma unitOpen_congr {t : X.Raw} (e : ∀ x ∈ U, s x = t x) :
    U ⊓ X.unitOpen s = U ⊓ X.unitOpen t := by
  apply le_antisymm
  · exact le_inf inf_le_left (le_unitOpen.mpr fun x hx => by
      rw [← e x hx.1]
      exact isUnit_of_mem_unitOpen hx.2)
  · exact le_inf inf_le_left (le_unitOpen.mpr fun x hx => by
      rw [e x hx.1]
      exact isUnit_of_mem_unitOpen hx.2)

variable (X)

@[simp] lemma unitOpen_one : X.unitOpen 1 = ⊤ :=
  unitOpen_eq_top.mpr isUnit_one

@[simp] lemma unitOpen_zero : X.unitOpen 0 = ⊥ :=
  bot_unique fun _ hx => (not_isUnit_zero (isUnit_of_mem_unitOpen hx)).elim

@[simp] lemma unitOpen_coe_unit (u : X.Rawˣ) : X.unitOpen u = ⊤ :=
  unitOpen_eq_top.mpr u.isUnit

@[simp] lemma unitOpen_mul (s t : X.Raw) :
    X.unitOpen (s * t) = X.unitOpen s ⊓ X.unitOpen t := by
  ext x
  simp [mem_unitOpen, IsUnit.mul_iff, eventually_and]

lemma unitOpen_pow (s : X.Raw) {n : ℕ} (hn : n ≠ 0) :
    X.unitOpen (s ^ n) = X.unitOpen s := by
  ext x
  simp [mem_unitOpen, isUnit_pow_iff hn]

lemma unitOpen_prod {ι : Type*} (I : Finset ι) (s : ι → X.Raw) :
    X.unitOpen (∏ i ∈ I, s i) = I.inf fun i => X.unitOpen (s i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih => rw [Finset.prod_insert hi, unitOpen_mul, ih, Finset.inf_insert]

variable {X}

@[simp]
lemma unitOpen_rawOf (X : Scheme.{u}) (U : X.Opens) (a : Γ(X, U)) :
    X.unitOpen (X.rawOf U a) = X.basicOpen a := by
  apply le_antisymm
  · intro x hx
    have hu := isUnit_of_mem_unitOpen hx
    by_cases h : x ∈ U
    · rw [X.rawOf_apply a h] at hu
      exact (X.mem_basicOpen a x h).mpr hu
    · simp [rawOf, h] at hu
  · exact le_unitOpen.mpr fun x hx => by
      rw [X.rawOf_apply a (X.basicOpen_le a hx)]
      exact (X.mem_basicOpen a x _).mp hx

lemma RegOn.unitOpen_eq (hs : X.RegOn U s) :
    U ⊓ X.unitOpen s = X.basicOpen hs.sectionOf := by
  rw [unitOpen_congr (t := X.rawOf U hs.sectionOf)
    (fun x hx => by rw [X.rawOf_apply _ hx, hs.germOs_sectionOf]),
    unitOpen_rawOf, inf_eq_right.mpr (X.basicOpen_le _)]

namespace Hom

variable (f : X ⟶ Y)

@[simp] lemma isUnit_rawMap (s : Y.Raw) (x : X) :
    IsUnit (f.rawMap s x) ↔ IsUnit (s (f x)) :=
  isUnit_map_iff (f.mapOs x) _

lemma preimage_unitOpen_le (s : Y.Raw) :
    f ⁻¹ᵁ Y.unitOpen s ≤ X.unitOpen (f.rawMap s) :=
  le_unitOpen.mpr fun x hx => (f.isUnit_rawMap s x).mpr
    (isUnit_of_mem_unitOpen (f.mem_preimage.mp hx))

lemma preimage_unitOpen_of_open (s : Y.Raw) (ho : IsOpenMap f) :
    f ⁻¹ᵁ Y.unitOpen s = X.unitOpen (f.rawMap s) := by
  refine le_antisymm (f.preimage_unitOpen_le s) (fun x hx => ?_)
  rw [f.mem_preimage, mem_unitOpen]
  refine Eventually.filter_mono (ho.nhds_le x) (eventually_map.mpr ?_)
  exact (mem_unitOpen.mp hx).mono fun y => (f.isUnit_rawMap s y).mp

/-! Additional API for restriction along open immersions. -/

lemma rawMap_surjective_of_injective (hi : Function.Injective f)
    (hs : ∀ x, Function.Surjective (f.mapOs x)) :
    Function.Surjective f.rawMap := by
  intro t
  have (y : Y) : ∃ a, ∀ x e, f.mapOs' x y e a = t x := by
    by_cases h : y ∈ Set.range f
    · obtain ⟨x, rfl⟩ := h
      obtain ⟨a, ha⟩ := hs x (t x)
      exact ⟨a, fun z e => by obtain rfl := hi e; exact ha⟩
    · exact ⟨0, fun x e => (h ⟨x,e⟩).elim⟩
  choose s hs using this
  exact ⟨s, funext fun x => hs (f x) x rfl⟩

lemma bijective_mapOs [IsOpenImmersion f] (x : X) : Function.Bijective (f.mapOs x) :=
  ConcreteCategory.bijective_of_isIso (f.stalkMap x)

lemma rawMap_surjective [IsOpenImmersion f] : Function.Surjective f.rawMap :=
  f.rawMap_surjective_of_injective f.isOpenEmbedding.injective
    fun x => (f.bijective_mapOs x).surjective

lemma regAt_rawMap_iff_of_open
    (ho : IsOpenMap f) (hi : ∀ x, Function.Injective (f.mapOs x))
    (x : X) (s : Y.Raw) :
    X.RegAt x (f.rawMap s) ↔ Y.RegAt (f x) s := by
  refine ⟨?_, fun h => h.map f x⟩
  intro h
  obtain ⟨t, ht, e⟩ := Y.exists_regAt (s (f x))
  have := (ht.map f x).eventuallyEq h (congrArg (f.mapOs x) e)
  exact ht.congr (Eventually.filter_mono (ho.nhds_le x)
    (eventually_map.mpr (this.mono fun z hz => hi z hz)))

lemma regAt_rawMap_iff [IsOpenImmersion f] (x : X) (s : Y.Raw) :
    X.RegAt x (f.rawMap s) ↔ Y.RegAt (f x) s :=
  f.regAt_rawMap_iff_of_open f.isOpenEmbedding.isOpenMap
    (fun y => (f.bijective_mapOs y).injective) x s

lemma regOn_rawMap_iff [IsOpenImmersion f] (U : Set X) (s : Y.Raw) :
    X.RegOn U (f.rawMap s) ↔ Y.RegOn (f '' U) s := by
  simp [Scheme.RegOn, f.regAt_rawMap_iff]

end Hom

end

end AlgebraicGeometry.Scheme
