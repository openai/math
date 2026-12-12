module
public import OAI.NumberTheory.Transcendence.Groups.Affine.Units
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Spectrum.Prime.Chevalley

/-!
# Nullstellensatz and consequences

* Vanishing ideals on affine spaces and units in the coordinate algebra.
* Regularity is local (and functions locally fractions are regular).
* Integral morphisms are closed.
* Chevalley's theorem.

The Nullstellensatz and Chevalley arguments transfer corresponding results
of mathlib.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Set

/-! ## Algebraic Nullstellensatz -/

section

variable (k K : Type*) [Field k] [Field K] [IsAlgClosed K] [Algebra k K]
variable {A : Type*} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]

/-- Maximal ideals are realized as kernels over an algebraically closed field. -/
theorem exists_algHom_ker {m : Ideal A} (hm : m.IsMaximal) :
    ∃ φ : A →ₐ[k] K, RingHom.ker φ = m := by
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  let i : A ⧸ m →ₐ[k] K := IsAlgClosed.lift
  refine ⟨i.comp (Ideal.Quotient.mkₐ k m), Ideal.ext fun x => ?_⟩
  exact (map_eq_zero_iff _ i.injective).trans Ideal.Quotient.eq_zero_iff_mem

/-- Nullstellensatz: membership in the radical can be tested on points. -/
theorem mem_radical_iff_forall_algHom {I : Ideal A} {a : A} :
    a ∈ I.radical ↔ ∀ φ : A →ₐ[k] K, I ≤ RingHom.ker φ → φ a = 0 := by
  constructor
  · intro ha φ hφ
    change a ∈ RingHom.ker φ
    rw [← (RingHom.ker_isPrime φ).radical]
    exact Ideal.radical_mono hφ ha
  · intro h
    have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
    rw [Ideal.radical_eq_jacobson]
    apply Ideal.mem_sInf.mpr
    rintro m ⟨hle, hm⟩
    obtain ⟨φ, rfl⟩ := exists_algHom_ker k K hm
    exact h φ hle

theorem eq_zero_of_forall_algHom [IsReduced A] {a : A}
    (h : ∀ φ : A →ₐ[k] K, φ a = 0) : a = 0 := by
  have ha : a ∈ (⊥ : Ideal A).radical :=
    (mem_radical_iff_forall_algHom k K).mpr fun φ _ => h φ
  rw [Ideal.isRadical_bot.radical] at ha
  exact ha

end

/-! ## Ideals and zero loci -/

variable {X Y : Type} [Preaffine X] [Preaffine Y]
variable {s t : Set X}
variable {I J : Ideal (coords X)}

theorem isMaximal_ker_point (x : X) : (RingHom.ker (point x)).IsMaximal :=
  RingHom.ker_isMaximal_of_surjective _ fun c => ⟨_, (point x).commutes c⟩

theorem injective_ker_point [ZSeparated X] :
    Function.Injective (fun x : X => RingHom.ker (point x)) := by
  intro x y h
  change RingHom.ker (point x) = RingHom.ker (point y) at h
  rw [← vanishingIdeal_singleton, ← vanishingIdeal_singleton] at h
  have he := congrArg zeroLocus h
  rw [zeroLocus_vanishingIdeal, zeroLocus_vanishingIdeal, zClosed_singleton.zClosure_eq,
    zClosed_singleton.zClosure_eq, singleton_eq_singleton_iff] at he
  exact he

section

variable [Affine X]

theorem isMaximal_iff_ker_point :
    I.IsMaximal ↔ ∃ x : X, RingHom.ker (point x) = I := by
  constructor
  · intro h
    obtain ⟨φ, hφ⟩ := exists_algHom_ker ℂ ℂ h
    obtain ⟨x, rfl⟩ := point_surjective φ
    exact ⟨x, hφ⟩
  · rintro ⟨x, rfl⟩
    exact isMaximal_ker_point x

/-- Nullstellensatz on affine spaces. -/
theorem vanishingIdeal_zeroLocus (I : Ideal (coords X)) :
    vanishingIdeal (zeroLocus I) = I.radical := by
  ext
  rw [mem_vanishingIdeal, mem_radical_iff_forall_algHom ℂ ℂ, point_surjective.forall]
  rfl

@[simp] theorem zeroLocus_eq_empty : zeroLocus I = ∅ ↔ I = ⊤ := by
  rw [← vanishingIdeal_eq_top_iff, vanishingIdeal_zeroLocus, Ideal.radical_eq_top]

theorem zIrreducible_zeroLocus_iff :
    ZIrreducible (zeroLocus I) ↔ I.radical.IsPrime := by
  rw [zIrreducible_iff_isPrime, vanishingIdeal_zeroLocus]

theorem zIrreducible_zeroLocus (hI : I.IsPrime) : ZIrreducible (zeroLocus I) := by
  rwa [zIrreducible_zeroLocus_iff, hI.radical]

theorem zeroLocus_subset_iff : zeroLocus I ⊆ zeroLocus J ↔ J ≤ I.radical := by
  rw [← le_vanishingIdeal_iff, vanishingIdeal_zeroLocus]

theorem ideal_eq_top_of_no_common_zero (h : ∀ x, ∃ f ∈ I, f.val x ≠ 0) :
    I = ⊤ := by
  apply zeroLocus_eq_empty.mp
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨f, hf, hf'⟩ := h x
  exact hf' (hx f hf)

theorem span_eq_top_iff {S : Set (coords X)} :
    Ideal.span S = ⊤ ↔ ∀ x, ∃ f ∈ S, f.val x ≠ 0 := by
  rw [← zeroLocus_eq_empty, zeroLocus_span, eq_empty_iff_forall_notMem]
  simp

theorem isUnit_coord_iff {f : coords X} : IsUnit f ↔ ∀ x, f.val x ≠ 0 := by
  rw [← Ideal.span_singleton_eq_top, span_eq_top_iff]
  simp

theorem Regular.inv_of_ne_zero {f : X → ℂ} (hf : Regular f) (h : ∀ x, f x ≠ 0) :
    Regular (fun x => (f x)⁻¹) := by
  obtain ⟨g, hg⟩ := isUnit_iff_exists_inv.mp (isUnit_coord_iff (f := hf.coord) |>.mpr h)
  exact (regular_coord g).congr fun x =>
    (inv_eq_of_mul_eq_one_right (congrFun (congrArg Subtype.val hg) x)).symm

theorem PrincipalChart.regular_iff {Z : Type} [Preaffine Z] {f : Y → Z} {d : Z → ℂ}
    (hf : PrincipalChart f d) {g : X → Y} :
    Regular g ↔ Regular (f ∘ g) :=
  ⟨fun h => hf.regular.comp h,
    fun h => hf.inducing.regular_iff.mpr (h.prodMk
      ((hf.regular_d.comp h).inv_of_ne_zero fun x => hf.ne_zero (g x)))⟩

theorem regular_units_complex_iff_val {f : X → ℂˣ} :
    Regular f ↔ Regular (fun x => (f x : ℂ)) :=
  principalChart_units.regular_iff

open Matrix in
theorem regular_GL_iff_val {n : Type} [Fintype n] [DecidableEq n] {f : X → GL n ℂ} :
    Regular f ↔ Regular (fun x => (f x).val) :=
  principalChart_GL.regular_iff

/-! ## Locality -/

/-- Local-fraction criterion. If everywhere one can multiply by a
nonvanishing regular function to bring a function into the coordinate
ring, it is globally regular. -/
theorem regular_of_denominators {f : X → ℂ}
    (h : ∀ x, ∃ d : X → ℂ, Regular d ∧ d x ≠ 0 ∧ Regular (fun y => f y * d y)) :
    Regular f := by
  let I : Ideal (coords X) :=
    { carrier := {d | Regular (fun y => f y * d.val y)}
      zero_mem' := by
        change Regular (fun y => f y * 0)
        simp only [mul_zero]
        exact regular_const
      add_mem' := fun {a b} (ha : Regular _) (hb : Regular _) =>
        (ha.add hb).congr fun _ => (mul_add ..).symm
      smul_mem' := fun a b (hb : Regular _) =>
        ((regular_coord a).mul hb).congr fun y => mul_left_comm (a.val y) _ _ }
  have hI : I = ⊤ := by
    apply ideal_eq_top_of_no_common_zero
    intro x
    obtain ⟨d, hd, hn, hr⟩ := h x
    exact ⟨hd.coord, hr, hn⟩
  have h1 : 1 ∈ I := by rw [hI]; trivial
  change Regular (fun y => f y * 1) at h1
  simpa only [mul_one] using h1

/-- Local fractions of regular functions are (globally) regular. -/
theorem regular_of_local_fraction {f : X → ℂ}
    (h : ∀ x, ∃ p q : X → ℂ, Regular p ∧ Regular q ∧ q x ≠ 0 ∧
      ∃ u, ZOpen u ∧ x ∈ u ∧ ∀ y ∈ u, f y * q y = p y) :
    Regular f := by
  apply regular_of_denominators
  intro x
  obtain ⟨p, q, hp, hq, hn, u, hu, hx, h⟩ := h x
  obtain ⟨d, hd, hd'⟩ := hu.exists_coord hx
  refine ⟨_, hq.mul (regular_coord d), mul_ne_zero hn hd,
    (hp.mul (regular_coord d)).congr fun y => ?_⟩
  by_cases hy : d.val y = 0
  · simp only [hy, mul_zero]
  · rw [← mul_assoc, h y (hd' hy)]

theorem regular_of_local {f : X → Y}
    (h : ∀ x, ∃ u : Set X, ZOpen u ∧ x ∈ u ∧ Regular (u.domRestrict f)) :
    Regular f := by
  intro g hg
  apply regular_iff.mp
  apply regular_of_local_fraction
  intro x
  obtain ⟨u, hu, hx, hr⟩ := h x
  obtain ⟨p, hp, he⟩ := regular_on_iff.mp ((regular_iff.mpr hg).comp hr)
  exact ⟨p, fun _ => 1, hp, regular_const, one_ne_zero, u, hu, hx,
    fun y hy => (mul_one _).trans (he ⟨y, hy⟩).symm⟩

theorem regular_of_principal {f : X → Y}
    (h : ∀ x, ∃ d : X → ℂ, Regular d ∧ d x ≠ 0 ∧
      Regular (fun p : rabinowitsch d => f p.val.1)) :
    Regular f := by
  intro g hg
  apply regular_iff.mp
  apply regular_of_local_fraction
  intro x
  obtain ⟨d, hd, hx, hr⟩ := h x
  obtain ⟨p, n, hp, he⟩ := hd.principalChart.exists_mul_pow
    ((regular_iff.mpr hg).comp hr)
  exact ⟨p, _, hp, hd.pow n, pow_ne_zero n hx, _, hd.zOpen_ne_zero, hx,
    fun y hy => he ⟨(y, _), mul_inv_cancel₀ hy⟩⟩

theorem Regular.piecewise [DecidablePred (· ∈ s)] {f g : X → Y}
    (hf : Regular f) (hg : Regular g) (h : ZOpen s) (h' : ZClosed s) :
    Regular (s.piecewise f g) := by
  apply regular_of_local
  intro x
  by_cases hx : x ∈ s
  · exact ⟨s, h, hx, (hf.restrict s).congr fun y => (piecewise_eq_of_mem _ _ _ y.prop).symm⟩
  · exact ⟨_, h'.compl, hx,
      (hg.restrict sᶜ).congr fun y => (piecewise_eq_of_notMem _ _ _ y.prop).symm⟩

/-- Two disjoint closed sets can be separated by a regular function. -/
theorem ZClosed.exists_regular_separating (hs : ZClosed s) (ht : ZClosed t)
    (h : Disjoint s t) :
    ∃ f : X → ℂ, Regular f ∧ (∀ x ∈ s, f x = 0) ∧ ∀ x ∈ t, f x = 1 := by
  have hI : vanishingIdeal s ⊔ vanishingIdeal t = ⊤ := by
    rw [← zeroLocus_eq_empty, zeroLocus_sup, zeroLocus_vanishingIdeal,
      zeroLocus_vanishingIdeal, hs.zClosure_eq, ht.zClosure_eq]
    exact h.inter_eq
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.mp ((Ideal.eq_top_iff_one _).mp hI)
  refine ⟨_, regular_coord a, mem_vanishingIdeal.mp ha, fun x hx => ?_⟩
  have ex : a.val x + b.val x = 1 := congrFun (congrArg Subtype.val e) x
  rwa [mem_vanishingIdeal.mp hb x hx, add_zero] at ex

end

/-! ## Passage to prime spectrum -/

open Topology TopologicalSpace

attribute [local instance high] zariski

/-- The evaluation map to Spec. -/
def toSpec (x : X) : PrimeSpectrum (coords X) :=
  ⟨RingHom.ker (point x), (isMaximal_ker_point x).isPrime⟩

@[simp] theorem toSpec_asIdeal (x : X) : (toSpec x).asIdeal = RingHom.ker (point x) := rfl

theorem preimage_toSpec_zeroLocus (I : Ideal (coords X)) :
    toSpec ⁻¹' PrimeSpectrum.zeroLocus (I : Set (coords X)) = zeroLocus I :=
  Set.ext fun x => (PrimeSpectrum.mem_zeroLocus (toSpec x) _).trans mem_zeroLocus_iff.symm

theorem continuous_toSpec : Continuous (toSpec (X := X)) := by
  apply continuous_iff_isClosed.mpr
  intro s hs
  obtain ⟨t, rfl⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus s).mp hs
  rw [← PrimeSpectrum.zeroLocus_span, preimage_toSpec_zeroLocus]
  exact zClosed_zeroLocus

theorem Regular.comap_toSpec {f : X → Y} (hf : Regular f) (x : X) :
    PrimeSpectrum.comap hf.pull.toRingHom (toSpec x) = toSpec (f x) :=
  PrimeSpectrum.ext (by ext; rfl)

/-- Over a complex point in the target, if there is a prime over it containing I,
then there is also a complex point in `V(I)` over it. -/
theorem Regular.image_zeroLocus [Affine X] [ZSeparated Y]
    {f : X → Y} (hf : Regular f) (I : Ideal (coords X)) :
    f '' zeroLocus I =
      toSpec ⁻¹' (PrimeSpectrum.comap hf.pull.toRingHom ''
        PrimeSpectrum.zeroLocus (I : Set (coords X))) := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨toSpec x, (PrimeSpectrum.mem_zeroLocus _ _).mpr (mem_zeroLocus_iff.mp hx),
      hf.comap_toSpec x⟩
  · rintro y ⟨p, hp, e⟩
    obtain ⟨m, hm, hpm⟩ := Ideal.exists_le_maximal p.asIdeal p.isPrime.ne_top
    obtain ⟨x, rfl⟩ := isMaximal_iff_ker_point.mp hm
    have hle : RingHom.ker (point y) ≤ RingHom.ker (point (f x)) := by
      rw [← toSpec_asIdeal y, ← e, ← toSpec_asIdeal (f x), ← hf.comap_toSpec]
      exact Ideal.comap_mono hpm
    have heq := (isMaximal_ker_point y).eq_of_le (isMaximal_ker_point (f x)).ne_top hle
    refine ⟨x, mem_zeroLocus_iff.mpr (le_trans ?_ hpm), injective_ker_point heq.symm⟩
    exact (PrimeSpectrum.mem_zeroLocus _ _).mp hp

theorem Regular.range_eq_preimage_toSpec [Affine X] [ZSeparated Y]
    {f : X → Y} (hf : Regular f) :
    range f = toSpec ⁻¹' range (PrimeSpectrum.comap hf.pull.toRingHom) := by
  simpa using hf.image_zeroLocus ⊥

theorem Regular.zClosed_image_of_integral [Affine X] [ZSeparated Y]
    {f : X → Y} (hf : Regular f) (hi : hf.pull.toRingHom.IsIntegral)
    (hs : ZClosed s) : ZClosed (f '' s) := by
  rw [← hs.zClosure_eq, ← zeroLocus_vanishingIdeal, hf.image_zeroLocus]
  exact (PrimeSpectrum.isClosedMap_comap_of_isIntegral _ hi _
    (PrimeSpectrum.isClosed_zeroLocus _)).preimage continuous_toSpec

/-! ## Chevalley -/

theorem Regular.pull_finitePresentation [ZFiniteType X] [ZFiniteType Y]
    {f : X → Y} (hf : Regular f) :
    hf.pull.toRingHom.FinitePresentation := by
  let := hf.pullAlgebra
  have := hf.pullAlgebra_tower
  have h := Algebra.FiniteType.of_restrictScalars_finiteType ℂ (coords Y) (coords X)
  exact RingHom.finitePresentation_algebraMap.mpr (Algebra.FinitePresentation.of_finiteType.mp h)

theorem Regular.zConstructible_range [Affine X] [ZFiniteType Y] [ZSeparated Y]
    {f : X → Y} (hf : Regular f) : ZConstructible (range f) := by
  rw [hf.range_eq_preimage_toSpec]
  exact (PrimeSpectrum.isConstructible_range_comap hf.pull_finitePresentation).preimage
    continuous_toSpec (fun _ _ _ _ _ _ => isCompact_zariski _)

/-- Chevalley's theorem: constructibility of images. -/
theorem ZConstructible.image [Affine X] [ZFiniteType Y] [ZSeparated Y]
    (hs : ZConstructible s) {f : X → Y} (hf : Regular f) :
    ZConstructible (f '' s) := by
  refine hs.induction_piece (P := fun s => ZConstructible (f '' s)) ?_ ?_
  · intro t ht d
    have := ht.affine
    have c := ((regular_coord d).restrict t).principalChart
    have := c.affine
    have h := ((hf.restrict t).comp c.regular).zConstructible_range
    rw [range_comp, c.range] at h
    have e : t ∩ {x | d.val x ≠ 0} =
        Subtype.val '' {x : t | t.domRestrict d.val x ≠ 0} := by
      ext x
      simp [Set.domRestrict, and_comm]
    rw [e, image_image]
    exact h
  · intro u v hu hv
    rw [image_union]
    exact hu.union hv

/-- The image contains a relatively open dense subset of its closure. -/
theorem Regular.exists_open_range [Affine X] [ZFiniteType Y] [ZSeparated Y]
    {f : X → Y} (hf : Regular f) :
    ∃ u, ZOpen u ∧ zClosure (range f) ∩ u ⊆ range f ∧
      zClosure (range f) ⊆ zClosure (zClosure (range f) ∩ u) :=
  hf.zConstructible_range.exists_relative_dense_open subset_zClosure (Subset.refl _)


/-! ## Realizing finitely generated algebras

To complete the dictionary: every finitely generated reduced complex
algebra is the coordinate algebra of its complex points, made affine
using evaluation functions. Along with `regularPullEquiv`, this gives
the contravariant correspondence on objects and morphisms.
-/

/-- Complex points of an algebra. -/
structure SpecPoints (A : Type) [CommRing A] [Algebra ℂ A] where
  hom : A →ₐ[ℂ] ℂ

namespace SpecPoints

variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ A] [Algebra ℂ B]

@[ext] theorem ext {x y : SpecPoints A} (h : x.hom = y.hom) : x = y := by
  cases x; cases y; congr

instance : Preaffine (SpecPoints A) where
  coords := (AlgHom.pi hom).range

/-- Evaluation: each algebra element gives a function. -/
def eval (A : Type) [CommRing A] [Algebra ℂ A] :
    A →ₐ[ℂ] coords (SpecPoints A) :=
  (AlgHom.pi hom).rangeRestrict

@[simp] theorem eval_apply (a : A) (x : SpecPoints A) :
    (eval A a).val x = x.hom a := rfl

theorem surjective_eval : Function.Surjective (eval A) := by
  rintro ⟨_, ⟨a, rfl⟩⟩
  exact ⟨a, rfl⟩

theorem injective_eval [Algebra.FiniteType ℂ A] [IsReduced A] :
    Function.Injective (eval A) :=
  (injective_iff_map_eq_zero _).mpr fun _ h =>
    eq_zero_of_forall_algHom ℂ ℂ (fun φ => congrFun (congrArg Subtype.val h) ⟨φ⟩)

/-- The coordinate algebra is the original algebra if reduced of finite type. -/
def coordsEquiv (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    [IsReduced A] : A ≃ₐ[ℂ] coords (SpecPoints A) :=
  AlgEquiv.ofBijective (eval A) ⟨injective_eval, surjective_eval⟩

@[simp] theorem coordsEquiv_apply [Algebra.FiniteType ℂ A] [IsReduced A]
    (a : A) (x : SpecPoints A) :
    (coordsEquiv A a).val x = x.hom a := rfl

theorem comp_eval (x : SpecPoints A) : (point x).comp (eval A) = x.hom := rfl

instance : ZSeparated (SpecPoints A) :=
  ⟨fun _ _ h => ext (by rw [← comp_eval, ← comp_eval, h])⟩

instance [Algebra.FiniteType ℂ A] : Affine (SpecPoints A) where
  fg := (Subalgebra.fg_iff_finiteType _).mpr
    (Algebra.FiniteType.of_surjective (eval A) surjective_eval)
  bijective_point := ⟨point_injective, fun φ =>
    ⟨⟨φ.comp (eval A)⟩, (AlgHom.cancel_right surjective_eval).mp rfl⟩⟩

theorem regular_iff {f : X → SpecPoints A} :
    Regular f ↔ ∀ a, Regular (fun x => (f x).hom a) := by
  constructor
  · exact fun hf a => (regular_coord (eval A a)).comp hf
  · rintro h _ ⟨a, rfl⟩
    exact (h a).mem_coords

/-- Induced map of points. -/
def comap (f : A →ₐ[ℂ] B) (x : SpecPoints B) : SpecPoints A := ⟨x.hom.comp f⟩

theorem regular_comap (f : A →ₐ[ℂ] B) : Regular (comap f) :=
  regular_iff.mpr fun a => regular_coord (eval B (f a))

@[simp] theorem pull_eval (f : A →ₐ[ℂ] B) (a : A) :
    (regular_comap f).pull (eval A a) = eval B (f a) := rfl

/-- Canonical map to complex points. -/
def ofPoint (x : X) : SpecPoints (coords X) := ⟨point x⟩

theorem regular_ofPoint : Regular (ofPoint (X := X)) :=
  regular_iff.mpr regular_coord

theorem zInducing_ofPoint : ZInducing (ofPoint (X := X)) :=
  regular_ofPoint.zInducing_iff.mpr fun g => ⟨eval _ g, rfl⟩

theorem zClosure_range_ofPoint :
    zClosure (range (ofPoint (X := X))) = univ := by
  apply eq_univ_of_forall
  rintro ⟨φ⟩
  apply zInducing_ofPoint.mem_zClosure_range_iff.mpr
  exact ⟨φ, (AlgHom.cancel_right surjective_eval).mp rfl⟩

theorem bijective_ofPoint [Affine X] : Function.Bijective (ofPoint (X := X)) :=
  ⟨zInducing_ofPoint.injective, by
    rintro ⟨φ⟩; obtain ⟨x, rfl⟩ := point_surjective φ; exact ⟨x, rfl⟩⟩

theorem comap_ofPoint {f : X → Y} (hf : Regular f) (x : X) :
    comap hf.pull (ofPoint x) = ofPoint (f x) := rfl

end SpecPoints

end OAI.NumberTheory.Transcendence.Groups
