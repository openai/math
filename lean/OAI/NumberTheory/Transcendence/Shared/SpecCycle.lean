module

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Eigenspace.Zero
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.DirectSum.LinearMap

/-! # Spectral cycles

Finite formal ℤ-linear combinations of scalars, with their natural partially
ordered ring structure. These are convenient for recording eigenvalues,
e.g. in point-count arguments. Convenient features:

* power sums (`moment`) detect equality in char 0
* over alg closed, `specCycle` converts any endomorphism into a nonnegative cycle,
  encoding the characteristic polynomial, with moments the traces of powers
* in consequence e.g. tensor products multiply the cycles

Open namespace `OAI.NumberTheory.Transcendence.SpecCycle` to enable the order instances.
-/

@[expose] public section
noncomputable section

open Function (Injective Surjective Exact)

namespace OAI.NumberTheory.Transcendence

/-- Spectral cycles, with pointwise order after `open SpecCycle`. -/
abbrev SpecCycle (K : Type*) := MonoidAlgebra ℤ K

namespace SpecCycle

variable {K L : Type*}

section Order

scoped instance : PartialOrder (SpecCycle K) :=
  { PartialOrder.lift (fun x : SpecCycle K => (x.coeff : K → ℤ))
      (fun _ _ h => by ext; exact congrFun h _) with
    le := fun x y => ∀ a, x.coeff a ≤ y.coeff a }

theorem le_coeff {x y : SpecCycle K} : x ≤ y ↔ ∀ a, x.coeff a ≤ y.coeff a := Iff.rfl

scoped instance : IsOrderedAddMonoid (SpecCycle K) where
  add_le_add_left x y h z := by
    intro a
    simp only [MonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact add_le_add_left (h a) _

variable [Monoid K]

/-- Single point class. -/
def eAtom : K →* SpecCycle K := MonoidAlgebra.of ℤ K

theorem coeff_eAtom (a b : K) [Decidable (a = b)] :
    (eAtom a).coeff b = if a = b then 1 else 0 :=
  Finsupp.single_apply (a := a) (b := (1 : ℤ))

@[simp] theorem eAtom_nonneg (a : K) : 0 ≤ eAtom a := by
  classical
  intro b
  change 0 ≤ (eAtom a).coeff b
  rw [coeff_eAtom]
  split <;> simp

/-- Reading support via comparison with a point. -/
theorem eAtom_le {x : SpecCycle K} (hx : 0 ≤ x) {a : K} :
    eAtom a ≤ x ↔ x.coeff a ≠ 0 := by
  classical
  constructor
  · intro h
    have := h a
    rw [coeff_eAtom, ite_eq_left rfl] at this
    omega
  · intro h b
    have h₀ : 0 ≤ x.coeff b := hx b
    rw [coeff_eAtom]
    split
    · subst b; omega
    · exact h₀

scoped instance : IsOrderedRing (SpecCycle K) :=
  letI : ZeroLEOneClass (SpecCycle K) := ⟨by simpa using eAtom_nonneg (1 : K)⟩
  IsOrderedRing.of_mul_nonneg fun x y hx hy a => by
    classical
    change 0 ≤ (x * y).coeff a
    rw [MonoidAlgebra.coeff_mul]
    refine Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => ?_
    dsimp only
    split
    · exact mul_nonneg (hx b) (hy c)
    · exact le_rfl

end Order

section Push

variable [Monoid K] [Monoid L] {F : Type*} [FunLike F K L] [MonoidHomClass F K L]

/-- Induction principle with `eAtom`. -/
@[elab_as_elim]
theorem atom_induction {p : SpecCycle K → Prop} (x : SpecCycle K)
    (atom : ∀ a, p (eAtom a))
    (add : ∀ x y, p x → p y → p (x + y))
    (zsmul : ∀ (n : ℤ) x, p x → p (n • x)) : p x :=
  MonoidAlgebra.induction_on x atom add zsmul

/-- Push points through a monoid homomorphism. -/
def mapAtoms (f : F) : SpecCycle K →+* SpecCycle L :=
  MonoidAlgebra.mapDomainRingHom ℤ (f : K →* L)

@[simp] theorem mapAtoms_eAtom (f : F) (a : K) :
    mapAtoms f (eAtom a) = eAtom (f a) :=
  MonoidAlgebra.mapDomain_single (f := f) (r := (1 : ℤ)) (a := a)

theorem coeff_mapAtoms {f : F} (hf : Injective f) (x : SpecCycle K) (a : K) :
    (mapAtoms f x).coeff (f a) = x.coeff a :=
  Finsupp.mapDomain_apply_of_injective hf x.coeff a

theorem mapAtoms_nonneg (f : F) {x : SpecCycle K} (h : 0 ≤ x) :
    0 ≤ mapAtoms f x :=
  Finsupp.mapDomain_nonneg (f := ⇑f) (g := x.coeff) h

theorem mapAtoms_mono (f : F) : Monotone (mapAtoms f) := fun _ _ h => by
  rw [← sub_nonneg, ← map_sub]
  exact mapAtoms_nonneg _ (sub_nonneg.mpr h)

end Push

section Moments

variable [Field K]

/-- Power sum character. -/
def moment (n : ℕ) : SpecCycle K →+* K :=
  (MonoidAlgebra.lift ℤ K K (powMonoidHom n)).toRingHom

@[simp] theorem moment_eAtom (n : ℕ) (a : K) : moment n (eAtom a) = a ^ n :=
  MonoidAlgebra.lift_of _ _

theorem moment_eq_sum (n : ℕ) (x : SpecCycle K) :
    moment n x = ∑ a ∈ x.coeff.support, (x.coeff a : K) * a ^ n := by
  simpa only [Finsupp.sum, zsmul_eq_mul, powMonoidHom_apply] using!
    MonoidAlgebra.lift_apply (powMonoidHom n) x

/-- Adams operation: raise atoms to a power. -/
def powAtoms (m : ℕ) : SpecCycle K →+* SpecCycle K :=
  mapAtoms (powMonoidHom m)

theorem powAtoms_mono (m : ℕ) : Monotone (powAtoms (K := K) m) := mapAtoms_mono _

@[simp] theorem powAtoms_eAtom (m : ℕ) (a : K) :
    powAtoms m (eAtom a) = eAtom (a ^ m) :=
  mapAtoms_eAtom _ _

@[simp] theorem moment_powAtoms (n m : ℕ) (x : SpecCycle K) :
    moment n (powAtoms m x) = moment (m * n) x := by
  induction x using atom_induction with
  | atom => rw [powAtoms_eAtom, moment_eAtom, moment_eAtom, pow_mul]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
  | zsmul z x hx => rw [map_zsmul, map_zsmul, map_zsmul, hx]

theorem moment_mapAtoms [Field L]
    {F : Type*} [FunLike F K L] [RingHomClass F K L]
    (f : F) (n : ℕ) (x : SpecCycle K) :
    moment n (mapAtoms f x) = f (moment n x) := by
  induction x using atom_induction with
  | atom => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | zsmul z x hx => simp only [map_zsmul, hx]

variable [CharZero K]

theorem eq_zero_of_initial_moments {x : SpecCycle K}
    (h : ∀ n < x.coeff.support.card, moment n x = 0) : x = 0 := by
  let s := x.coeff.support
  let e := s.equivFin.symm
  have he : (fun j => (x.coeff (e j) : K)) = 0 := by
    refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
      (f := fun j => (e j : K)) (Subtype.val_injective.comp e.injective) ?_
    intro n
    rw [e.sum_comp (fun a : s => (x.coeff a : K) * (a : K) ^ n.val),
      Finset.sum_coe_sort _ (fun a => (x.coeff a : K) * a ^ n.val),
      ← moment_eq_sum, h _ n.isLt]
  ext a
  change x.coeff a = 0
  by_contra hne
  have := congrFun he (e.symm ⟨a, Finsupp.mem_support_iff.mpr hne⟩)
  simp [hne] at this

theorem moment_ext {x y : SpecCycle K} (h : ∀ n, moment n x = moment n y) :
    x = y := by
  apply sub_eq_zero.mp
  apply eq_zero_of_initial_moments
  intro n _
  rw [map_sub, h, sub_self]

end Moments

section Spectrum

open Polynomial

variable [Field K]

/-- Cycle of all roots of a polynomial, with multiplicity. -/
def rootCycle (p : K[X]) : SpecCycle K := (p.roots.map eAtom).sum

theorem coeff_rootCycle (p : K[X]) (a : K) :
    (rootCycle p).coeff a = p.rootMultiplicity a := by
  classical
  rw [← count_roots, rootCycle]
  induction p.roots using Multiset.induction with
  | empty => simp
  | cons b s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, MonoidAlgebra.coeff_add,
      Finsupp.add_apply, ih, coeff_eAtom, Multiset.count_cons]
    by_cases h : b = a
    · simp [h, add_comm]
    · simp [h, Ne.symm h]

@[simp] theorem rootCycle_nonneg (p : K[X]) : 0 ≤ rootCycle p := by
  intro a
  rw [coeff_rootCycle]
  exact Int.natCast_nonneg _

theorem rootCycle_inj {p q : K[X]} (hp : p.Splits) (hmp : p.Monic)
    (hq : q.Splits) (hmq : q.Monic) (h : rootCycle p = rootCycle q) : p = q := by
  classical
  have hr : p.roots = q.roots := by
    refine Multiset.ext.mpr fun a => ?_
    rw [count_roots, count_roots, ← Int.natCast_inj, ← coeff_rootCycle, h, coeff_rootCycle]
  exact (hp.eq_prod_roots_of_monic hmp).trans (by rw [hr]; exact (hq.eq_prod_roots_of_monic hmq).symm)

theorem rootCycle_map [Field L] {p : K[X]} (hp : p.Splits) (σ : K →+* L) :
    rootCycle (p.map σ) = mapAtoms σ (rootCycle p) := by
  simp [rootCycle, hp.roots_map σ, map_multiset_sum]

theorem eAtom_le_rootCycle {a : K} {p : K[X]} (hp : p ≠ 0) :
    eAtom a ≤ rootCycle p ↔ p.IsRoot a := by
  rw [eAtom_le (rootCycle_nonneg _), coeff_rootCycle, Int.natCast_ne_zero,
    ← Nat.pos_iff_ne_zero, rootMultiplicity_pos', and_iff_right hp]

variable {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module K V] [Module K W]
  [Module.Finite K V] [Module.Finite K W]

/-- Eigenvalue cycle. -/
def specCycle (f : Module.End K V) : SpecCycle K := rootCycle f.charpoly

@[simp] theorem specCycle_nonneg (f : Module.End K V) : 0 ≤ specCycle f :=
  rootCycle_nonneg _

theorem coeff_specCycle (f : Module.End K V) (a : K) :
    (specCycle f).coeff a = f.charpoly.rootMultiplicity a :=
  coeff_rootCycle _ _

theorem eAtom_le_specCycle (f : Module.End K V) (a : K) :
    eAtom a ≤ specCycle f ↔ f.HasEigenvalue a :=
  (eAtom_le_rootCycle f.charpoly_monic.ne_zero).trans
    (f.hasEigenvalue_iff_isRoot_charpoly a).symm

theorem specCycle_inj [IsAlgClosed K] {f : Module.End K V} {g : Module.End K W} :
    specCycle f = specCycle g ↔ f.charpoly = g.charpoly :=
  ⟨rootCycle_inj (IsAlgClosed.splits _) f.charpoly_monic
    (IsAlgClosed.splits _) g.charpoly_monic, fun h => congrArg rootCycle h⟩

-- Compare the use of `trace_eq_sum_trace_restrict'` in
-- Mathlib.Algebra.DirectSum.LinearMap, which inspired this proof.
open LinearMap in
theorem moment_specCycle [IsAlgClosed K] (n : ℕ) (f : Module.End K V) :
    moment n (specCycle f) = trace K V (f ^ n) := by
  classical
  have hm (n : ℕ) (a : K) := f.mapsTo_maxGenEigenspace_of_comm
    ((Commute.refl f).pow_right n) a
  have hi := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    f.independent_maxGenEigenspace f.iSup_maxGenEigenspace_eq_top
  have hf : {a | f.maxGenEigenspace a ≠ ⊥}.Finite :=
    WellFoundedGT.finite_ne_bot_of_iSupIndep f.independent_maxGenEigenspace
  have he : (specCycle f).coeff.support = hf.toFinset := by
    ext a
    rw [Finsupp.mem_support_iff, coeff_specCycle,
      ← finrank_maxGenEigenspace_eq]
    simp [Submodule.finrank_eq_zero]
  rw [moment_eq_sum, he, trace_eq_sum_trace_restrict' hi hf (hm n)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [coeff_specCycle, ← finrank_maxGenEigenspace_eq, Int.cast_natCast]
  induction n with
  | zero =>
    rw [pow_zero, mul_one]
    exact (trace_one _ _).symm
  | succ n ih =>
    let g := (f ^ n).restrict (hm n a)
    let h := f.restrict (f.mapsTo_maxGenEigenspace_of_comm (Commute.refl f) a)
    have hc : Commute g h := restrict_commute ((Commute.refl f).pow_left n) _ _
    change _ = trace K _ (g ∘ₗ h)
    rw [trace_comp_eq_mul_of_commute_of_isNilpotent a hc
      (f.isNilpotent_restrict_maxGenEigenspace_sub_algebraMap a),
      pow_succ, ← mul_assoc, ih, mul_comm]

variable [IsAlgClosed K] [CharZero K]

theorem specCycle_pow (f : Module.End K V) (n : ℕ) :
    specCycle (f ^ n) = powAtoms n (specCycle f) := by
  apply moment_ext
  intro m
  rw [moment_specCycle, moment_powAtoms, moment_specCycle, pow_mul]

theorem specCycle_smul (f : Module.End K V) (a : K) :
    specCycle (a • f) = eAtom a * specCycle f := by
  apply moment_ext
  intro m
  rw [moment_specCycle, map_mul, moment_eAtom, moment_specCycle, smul_pow,
    map_smul, smul_eq_mul]

theorem specCycle_one :
    specCycle (1 : Module.End K V) = Module.finrank K V := by
  apply moment_ext
  intro m
  rw [moment_specCycle, one_pow, LinearMap.trace_one, map_natCast]

theorem specCycle_subsingleton (f : Module.End K V) [Subsingleton V] :
    specCycle f = 0 := by
  rw [Subsingleton.elim f 1, specCycle_one]
  rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero]

theorem specCycle_tensor (f : Module.End K V) (g : Module.End K W) :
    specCycle (TensorProduct.map f g) = specCycle f * specCycle g := by
  apply moment_ext
  intro m
  rw [moment_specCycle, map_mul, moment_specCycle, moment_specCycle, TensorProduct.map_pow,
    LinearMap.trace_tensorProduct']

end Spectrum

section Exact

open LinearMap

variable [Field K] {U V W : Type*}
  [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module K U] [Module K V] [Module K W]
  {f : Module.End K U} {g : Module.End K V} {h : Module.End K W}

theorem pow_intertwine {i : U →ₗ[K] V} (he : i ∘ₗ f = g ∘ₗ i) (n : ℕ) :
    i ∘ₗ (f ^ n) = (g ^ n) ∘ₗ i := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      ← comp_assoc, ih, comp_assoc, he, comp_assoc]

variable [Module.Finite K U] [Module.Finite K V] [Module.Finite K W]

theorem trace_exact {i : U →ₗ[K] V} {p : V →ₗ[K] W}
    (hi : Injective i) (hp : Surjective p) (ex : Exact i p)
    (ei : i ∘ₗ f = g ∘ₗ i) (ep : p ∘ₗ g = h ∘ₗ p) :
    trace K V g = trace K U f + trace K W h := by
  obtain ⟨r₀, hr₀⟩ := i.exists_leftInverse_of_injective (ker_eq_bot.mpr hi)
  obtain ⟨s, hs⟩ := p.exists_rightInverse_of_surjective (range_eq_top.mpr hp)
  let r := r₀ ∘ₗ (LinearMap.id - s ∘ₗ p)
  have hr : r ∘ₗ i = LinearMap.id := by
    ext x
    change r₀ (i x - s (p (i x))) = x
    rw [ex.apply_apply_eq_zero, map_zero, sub_zero]
    exact DFunLike.congr_fun hr₀ x
  have eq : i ∘ₗ r + s ∘ₗ p = LinearMap.id := by
    ext x
    change i (r₀ (x - s (p x))) + s (p x) = x
    have eq : p (x - s (p x)) = 0 :=
      (map_sub p ..).trans <| sub_eq_zero.mpr (DFunLike.congr_fun hs (p x)).symm
    obtain ⟨u, hu⟩ := (ex _).mp eq
    have hu₀ : r₀ (i u) = u := DFunLike.congr_fun hr₀ u
    rw [← hu, hu₀, hu, sub_add_cancel]
  rw [← id_comp g, ← eq, add_comp, map_add]
  congr 1
  · rw [comp_assoc, trace_comp_comm', comp_assoc, ← ei, ← comp_assoc, hr, id_comp]
  · rw [comp_assoc, ep, trace_comp_comm', comp_assoc, hs, comp_id]

variable [IsAlgClosed K] [CharZero K]

theorem specCycle_exact {i : U →ₗ[K] V} {p : V →ₗ[K] W}
    (hi : Injective i) (hp : Surjective p) (ex : Exact i p)
    (ei : i ∘ₗ f = g ∘ₗ i) (ep : p ∘ₗ g = h ∘ₗ p) :
    specCycle g = specCycle f + specCycle h := by
  apply moment_ext
  intro n
  rw [moment_specCycle, map_add, moment_specCycle, moment_specCycle]
  exact trace_exact hi hp ex (pow_intertwine ei n) (pow_intertwine ep n)

omit [Module.Finite K U] [Module.Finite K V] [IsAlgClosed K] [CharZero K] in
private theorem into_image {i : U →ₗ[K] V} (ei : i ∘ₗ f = g ∘ₗ i) :
    ∀ ⦃x⦄, x ∈ range i → g x ∈ range i := by
  rintro _ ⟨x, rfl⟩
  exact ⟨f x, DFunLike.congr_fun ei x⟩

theorem specCycle_le_of_injective {i : U →ₗ[K] V} (hi : Injective i)
    (ei : i ∘ₗ f = g ∘ₗ i) : specCycle f ≤ specCycle g := by
  let h := (range i).mapQ (range i) g (into_image ei)
  rw [specCycle_exact (h := h) hi (range i).mkQ_surjective i.exact_map_mkQ_range ei rfl]
  exact le_add_of_nonneg_right (specCycle_nonneg _)

theorem specCycle_le_of_surjective {p : V →ₗ[K] W} (hp : Surjective p)
    (ep : p ∘ₗ g = h ∘ₗ p) : specCycle h ≤ specCycle g := by
  let f : Module.End K (ker p) := g.restrict fun x (hx : p x = 0) =>
    show p (g x) = 0 from (DFunLike.congr_fun ep x).trans (by simp [hx])
  rw [specCycle_exact (f := f) (ker p).subtype_injective hp p.exact_subtype_ker_map rfl ep]
  exact le_add_of_nonneg_left (specCycle_nonneg _)

theorem specCycle_of_bijective {i : U →ₗ[K] V} (hi : Function.Bijective i)
    (ei : i ∘ₗ f = g ∘ₗ i) : specCycle f = specCycle g :=
  le_antisymm (specCycle_le_of_injective hi.1 ei) (specCycle_le_of_surjective hi.2 ei)

omit [Module.Finite K W] in
private theorem image_computation {i : U →ₗ[K] V} {p : V →ₗ[K] W}
    (hi : Injective i) (ex : Exact i p)
    (ei : i ∘ₗ f = g ∘ₗ i) (ep : p ∘ₗ g = h ∘ₗ p) :
    specCycle g = specCycle f + specCycle (h.restrict (into_image ep)) := by
  refine specCycle_exact hi p.surjective_rangeRestrict
    (fun x => ?_) ei (by ext x; exact DFunLike.congr_fun ep x)
  rw [← ex]
  exact Subtype.ext_iff

/-- Bound from left-exact sequence. -/
theorem specCycle_exact_le {i : U →ₗ[K] V} {p : V →ₗ[K] W}
    (hi : Injective i) (ex : Exact i p)
    (ei : i ∘ₗ f = g ∘ₗ i) (ep : p ∘ₗ g = h ∘ₗ p) :
    specCycle g - specCycle f ≤ specCycle h := by
  rw [image_computation hi ex ei ep, add_sub_cancel_left]
  exact specCycle_le_of_injective (range p).subtype_injective rfl

/-- Bound from four-term left-exact sequence. -/
theorem specCycle_exact₄_le {M : Type*} [AddCommGroup M] [Module K M] [Module.Finite K M]
    {k : Module.End K M}
    {i : U →ₗ[K] V} {p : V →ₗ[K] W} {q : W →ₗ[K] M}
    (hi : Injective i) (ex : Exact i p) (ex' : Exact p q)
    (ei : i ∘ₗ f = g ∘ₗ i) (ep : p ∘ₗ g = h ∘ₗ p) (eq : q ∘ₗ h = k ∘ₗ q) :
    specCycle h - (specCycle g - specCycle f) ≤ specCycle k := by
  rw [image_computation hi ex ei ep, add_sub_cancel_left]
  refine specCycle_exact_le (range p).subtype_injective (fun x => ?_) rfl eq
  rw [ex']
  change x ∈ range p ↔ _
  exact Subtype.range_val.symm ▸ Iff.rfl

theorem specCycle_prod (f : Module.End K U) (g : Module.End K V) :
    specCycle (prodMap f g) = specCycle f + specCycle g := by
  apply moment_ext
  intro n
  rw [moment_specCycle, map_add, moment_specCycle, moment_specCycle, ← trace_prodMap']
  congr 1
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, pow_succ, pow_succ, ih]
    rfl

variable {ι : Type*} {M : ι → Type*} [∀ i, AddCommGroup (M i)]
  [∀ i, Module K (M i)] [∀ i, Module.Finite K (M i)]

/-- Direct sum using explicit structure maps. -/
theorem specCycle_sum (s : Finset ι) (k : ∀ i, Module.End K (M i))
    (a : ∀ i, M i →ₗ[K] V) (b : ∀ i, V →ₗ[K] M i)
    (hs : ∑ i ∈ s, a i ∘ₗ b i = LinearMap.id)
    (hb : ∀ i ∈ s, b i ∘ₗ a i = LinearMap.id)
    (ha : ∀ i ∈ s, a i ∘ₗ k i = g ∘ₗ a i) :
    specCycle g = ∑ i ∈ s, specCycle (k i) := by
  apply moment_ext
  intro n
  rw [moment_specCycle, map_sum]
  have he : ∑ i ∈ s, (g ^ n) ∘ₗ (a i ∘ₗ b i) = g ^ n := by
    apply LinearMap.ext
    intro x
    have ht := DFunLike.congr_fun hs x
    rw [LinearMap.sum_apply, id_apply] at ht
    rw [LinearMap.sum_apply]
    simp only [comp_apply, ← map_sum]
    exact congrArg (g ^ n) ht
  rw [← he, map_sum]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  rw [moment_specCycle, ← comp_assoc, ← pow_intertwine (ha i hi),
    trace_comp_comm', ← comp_assoc, hb i hi, id_comp]

theorem specCycle_pi [Fintype ι] (k : ∀ i, Module.End K (M i)) :
    specCycle (piMap k) = ∑ i, specCycle (k i) := by
  classical
  apply specCycle_sum _ _ (single K M) proj
  · apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    exact sum_single_apply M x
  · intro i _
    apply LinearMap.ext
    intro x
    simp
  · intro i _
    apply LinearMap.ext
    intro x
    funext j
    change Pi.single i (k i x) j = k j (Pi.single i x j)
    by_cases e : j = i
    · subst j; simp
    · simp [e]

end Exact

section Arbitrary

open LinearMap

variable [Field K] [CharZero K] {V W : Type*} [AddCommGroup V] [AddCommGroup W]
  [Module K V] [Module K W] [Module.Finite K V] [Module.Finite K W]

theorem charpoly_eq_iff_trace_pow (f : Module.End K V) (g : Module.End K W) :
    f.charpoly = g.charpoly ↔ ∀ n : ℕ, trace K V (f ^ n) = trace K W (g ^ n) := by
  let L := AlgebraicClosure K
  rw [← (Polynomial.map_injective (algebraMap K L) (algebraMap K L).injective).eq_iff,
    ← charpoly_baseChange, ← charpoly_baseChange, ← specCycle_inj]
  constructor
  · intro h n
    apply (algebraMap K L).injective
    rw [← trace_baseChange, ← trace_baseChange, baseChange_pow, baseChange_pow,
      ← moment_specCycle, ← moment_specCycle, h]
  · intro h
    apply moment_ext
    intro n
    rw [moment_specCycle, moment_specCycle, ← baseChange_pow, ← baseChange_pow,
      trace_baseChange, trace_baseChange, h]

theorem nilpotent_iff_trace_pow (f : Module.End K V) :
    IsNilpotent f ↔ ∀ n : ℕ, trace K V (f ^ (n + 1)) = 0 := by
  have h0 : IsNilpotent (0 : Module.End K V) := ⟨1, pow_one _⟩
  rw [isNilpotent_iff_charpoly, ← (isNilpotent_iff_charpoly _).mp h0,
    charpoly_eq_iff_trace_pow]
  constructor
  · intro h n
    rw [h, pow_succ, mul_zero, map_zero]
  · rintro h (_ | n)
    · simp
    · rw [h, pow_succ, mul_zero, map_zero]

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem matrix_charpoly_eq_iff_trace_pow (A : Matrix m m K) (B : Matrix n n K) :
    A.charpoly = B.charpoly ↔ ∀ i : ℕ, (A ^ i).trace = (B ^ i).trace := by
  rw [← Matrix.charpoly_toLin', ← Matrix.charpoly_toLin', charpoly_eq_iff_trace_pow]
  simp only [← Matrix.toLin'_pow, Matrix.trace_toLin'_eq]

theorem matrix_nilpotent_iff_trace_pow (A : Matrix m m K) :
    IsNilpotent A ↔ ∀ i : ℕ, (A ^ (i + 1)).trace = 0 := by
  rw [← IsNilpotent.map_iff Matrix.toLinAlgEquiv'.injective]
  change IsNilpotent (Matrix.toLin' A) ↔ _
  rw [nilpotent_iff_trace_pow]
  simp only [← Matrix.toLin'_pow, Matrix.trace_toLin'_eq]

end Arbitrary

end SpecCycle

end OAI.NumberTheory.Transcendence
