import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
A nonnegative cochain complex with finite cohomology has an Euler characteristic. The connecting map
for a degreewise surjection gives additivity in short exact sequences.
-/

namespace OAI.Topology.AlexanderSpanier

open Function LinearMap

noncomputable section

variable (R : Type) [Ring R]

/-- Concrete nonnegative cochain complex. -/
structure Complex where
  M : ℕ → ModuleCat.{0} R
  d : ∀ (n : ℕ), M n →ₗ[R] M (n+1)
  d_comp_d : ∀ n x, d (n+1) (d n x) = 0

variable {R}

namespace Complex
variable (C : Complex R)

abbrev Z (n) := ker (C.d n)

def B : ∀ n, Submodule R (C.M n)
  | 0 => ⊥
  | n+1 => range (C.d n)

@[simp] theorem mem_Z {n x} : x ∈ C.Z n ↔ C.d n x = 0 := Iff.rfl

@[simp] theorem mem_B_zero {x} : x ∈ C.B 0 ↔ x = 0 := Iff.rfl

@[simp] theorem mem_B_succ (n) (x) : x ∈ C.B (n+1) ↔ ∃ y, C.d n y = x := Iff.rfl

def boundariesInCycles (n) : Submodule R (C.Z n) := (C.B n).comap (C.Z n).subtype

abbrev H (n) := C.Z n ⧸ C.boundariesInCycles n

def cls (n) : C.Z n →ₗ[R] C.H n := (C.boundariesInCycles n).mkQ

theorem cls_surjective (n) : Surjective (C.cls n) := (C.boundariesInCycles n).mkQ_surjective

theorem cls_eq_zero {n} {x : C.Z n} : C.cls n x = 0 ↔ (x : C.M n) ∈ C.B n :=
  Submodule.Quotient.mk_eq_zero _

theorem cls_eq {n} {x y : C.Z n} : C.cls n x = C.cls n y ↔ x.val-y.val ∈ C.B n := by
  rw [← sub_eq_zero, ← map_sub, cls_eq_zero]; rfl

variable (D : Complex R)

structure Map where
  component : ∀ n, C.M n →ₗ[R] D.M n
  commutes : ∀ n x, D.d n (component n x) = component (n+1) (C.d n x)

def Map.id : Map C C := ⟨fun _ => LinearMap.id, fun _ _ => rfl⟩

namespace Map
variable {C D} (f : Map C D) {E : Complex R}

def onZ (n) : C.Z n →ₗ[R] D.Z n := ((f.component n).comp (C.Z n).subtype).codRestrict _ (by
  intro x; rw [mem_Z, LinearMap.comp_apply, Submodule.subtype_apply, f.commutes, C.mem_Z.mp x.prop, map_zero])

@[simp] lemma onZ_val (n) (x) : (f.onZ n x).val = f.component n x.val := rfl

lemma maps_boundaries (n) (x) (hx : x ∈ C.B n) : f.component n x ∈ D.B n := by
  cases n with
  | zero => simp [C.mem_B_zero.mp hx]
  | succ n => obtain ⟨y,rfl⟩ := (C.mem_B_succ n x).mp hx; exact ⟨_, f.commutes n y⟩

def onH (n) : C.H n →ₗ[R] D.H n := (C.boundariesInCycles n).mapQ (D.boundariesInCycles n) (f.onZ n)
  (fun _ hx => f.maps_boundaries _ _ hx)

@[simp] lemma onH_cls (n) (x) : f.onH n (C.cls n x) = D.cls n (f.onZ n x) := rfl

def comp (g : Map D E) : Map C E :=
  ⟨fun n => (g.component n).comp (f.component n), by simp [f.commutes, g.commutes]⟩

@[simp] lemma comp_apply (g : Map D E) (n x) :
    (f.comp g).component n x = g.component n (f.component n x) := rfl

lemma onH_comp (g : Map D E) (n x) : (f.comp g).onH n x = g.onH n (f.onH n x) := by
  obtain ⟨x, rfl⟩ := C.cls_surjective n x; simp; rfl

lemma onH_congr {f g : Map C D} {n} (h : ∀ x : C.Z n, f.component n x.val - g.component n x.val ∈
      D.B n) :
    f.onH n = g.onH n := by
  apply LinearMap.ext; intro x; obtain ⟨x, rfl⟩ := C.cls_surjective _ x; rw [onH_cls, onH_cls]; exact D.cls_eq.mpr (h x)

lemma onH_id (C : Complex R) (n x) : (id C).onH n x = x := by
  obtain ⟨x, rfl⟩ := C.cls_surjective _ x; rw [onH_cls]; rfl

theorem bijective_onH (h : ∀ n, Bijective (f.component n)) (n) : Bijective (f.onH n) := by
  let e := fun i => LinearEquiv.ofBijective (f.component i) (h i)
  let g : Map D C := ⟨fun i => (e i).symm.toLinearMap, fun i x => (h (i+1)).1 (by
    obtain ⟨y, rfl⟩ := (h i).2 x
    change f.component _ (C.d i ((e i).symm (e i y))) = e (i+1) ((e (i+1)).symm _)
    rw [LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply, f.commutes])⟩
  constructor
  · apply LeftInverse.injective (g := g.onH n); intro x
    rw [← onH_comp, show (f.comp g).onH n = (id C).onH n from ?_, onH_id]
    apply onH_congr; intro z; convert (C.B n).zero_mem
    exact sub_eq_zero.mpr ((e n).symm_apply_apply z.val)
  apply RightInverse.surjective (g := g.onH n); intro x
  rw [← onH_comp, show (g.comp f).onH n = (id D).onH n from ?_, onH_id]
  apply onH_congr; intro z; convert (D.B n).zero_mem
  exact sub_eq_zero.mpr ((e n).apply_symm_apply z.val)

end Map

/-! The exact sequence calculations needed below are just for a projection, surjective on
cochains in each degree. Give an explicit linear connecting map on classes. -/
namespace SurjectiveMap
variable {C D} (f : Map C D)

def kernel : Complex R where
  M n := ModuleCat.of R ↥(ker (f.component n))
  d n := ((C.d n).comp (ker (f.component n)).subtype).codRestrict _ (fun v => by
    change f.component (n+1) (C.d n v.val) = 0; rw [← f.commutes, mem_ker.mp v.prop, map_zero])
  d_comp_d n x := Subtype.ext (C.d_comp_d n x.val)

abbrev kernelComplex (f : Map C D) := kernel f

def inclusion : Map (kernelComplex f) C := ⟨fun n => (ker (f.component n)).subtype, fun _ _ => rfl⟩

variable (h : ∀ n, Surjective (f.component n))

def liftDifferential (n) (x : C.M n) (hx : f.component n x ∈ D.Z n) :
    (kernelComplex f).Z (n+1) := by
  refine ⟨(show ker (f.component (n+1)) from ⟨C.d n x, ?_⟩), ?_⟩
  · rw [mem_ker, ← f.commutes]; exact hx
  exact Subtype.ext (C.d_comp_d n x)

def deltaLift (n) (v : D.Z n) (x : C.M n) (e : f.component n x = v.val) :
    (kernelComplex f).H (n+1) :=
  (kernelComplex f).cls _ (liftDifferential f n x (by rw [e]; exact v.prop))

lemma deltaLift_eq (n) (v : D.Z n) (x y) (he : f.component n x = v.val)
    (hg : f.component n y = v.val) :
    deltaLift f n v x he = deltaLift f n v y hg := by
  refine (kernelComplex f).cls_eq.mpr ⟨(show ker (f.component n) from ⟨x-y, by simp [he, hg]⟩), ?_⟩
  exact Subtype.ext (map_sub (C.d n) x y)

private def δz (n) (v : D.Z n) :=
  deltaLift f n v (Classical.choose (h n v.val)) (Classical.choose_spec (h n v.val))

private lemma δz_eq (n) (v : D.Z n) (x) (he : f.component n x = v.val) :
    δz f h n v = deltaLift f n v x he :=
  deltaLift_eq ..

def deltaZ (n) : D.Z n →ₗ[R] (kernelComplex f).H (n+1) where
  toFun := δz f h n
  map_add' u v := by
    obtain ⟨x, hx⟩ := h n u.val; obtain ⟨y, hy⟩ := h n v.val
    rw [δz_eq f h n u x hx, δz_eq f h n v y hy, δz_eq f h n (u+v) (x+y) (by simp [hx, hy])]
    unfold deltaLift; rw [← map_add ((kernelComplex f).cls _)]; exact congrArg _ (Subtype.ext (Subtype.ext (map_add (C.d n) x y)))
  map_smul' r u := by
    obtain ⟨x, hx⟩ := h n u.val
    rw [δz_eq f h n u x hx, δz_eq f h n (r • u) (r • x) (by simp [hx])]
    unfold deltaLift; simp only [RingHom.id_apply, ← map_smul]; exact congrArg _ (Subtype.ext (Subtype.ext (map_smul (C.d n) r x)))

def delta (n) : D.H n →ₗ[R] (kernelComplex f).H (n+1) :=
  (D.boundariesInCycles n).liftQ (deltaZ f h n) (by
  intro x hx
  change deltaZ f h n x = 0
  change x.val ∈ D.B n at hx
  cases n with
  | zero => rw [show x = 0 from Subtype.ext hx,map_zero]
  | succ n =>
    obtain ⟨y, hy⟩ := (D.mem_B_succ _ _).mp hx
    obtain ⟨z, rfl⟩ := h n y
    change δz f h (n+1) x = _
    rw [δz_eq f h (n+1) x (C.d n z) (by rw [← f.commutes]; exact hy)]
    apply (kernelComplex f).cls_eq_zero.mpr
    exact ⟨0, (map_zero _).trans (Subtype.ext (C.d_comp_d n z).symm)⟩)

theorem delta_eq (n) (v : D.Z n) (x) (he : f.component n x = v.val) :
    delta f h n (D.cls n v) = deltaLift f n v x he := δz_eq f h n v x he

include h in
theorem exact_inclusion (n) : Exact ((inclusion f).onH n) (f.onH n) := by
  intro v; constructor
  · obtain ⟨x, rfl⟩ := C.cls_surjective n v
    rw [Map.onH_cls, D.cls_eq_zero]; intro hz
    let useZ (n) (b : C.Z n) (e : f.component n b.val = 0) : (kernelComplex f).Z n :=
      ⟨(⟨b.val, e⟩ : ker _), Subtype.ext (C.mem_Z.mp b.prop)⟩
    cases n with
    | zero => exact ⟨(kernelComplex f).cls 0 (useZ 0 x hz), rfl⟩
    | succ n =>
      obtain ⟨y, hy⟩ := (D.mem_B_succ _ _).mp hz
      obtain ⟨z, rfl⟩ := h n y
      have hd : C.d n z ∈ C.Z (n+1) := C.d_comp_d n z
      let b := x - ⟨_, hd⟩
      have hb : f.component (n+1) b.val = 0 := by
        rw [Submodule.coe_sub, map_sub, sub_eq_zero, ← f.commutes]; exact hy.symm
      refine ⟨(kernelComplex f).cls (n+1) (useZ _ b hb), ?_⟩
      rw [Map.onH_cls]; apply C.cls_eq.mpr
      exact ⟨-z, by change C.d _ _ = x.val-C.d n z - x.val; rw [map_neg]; abel⟩
  rintro ⟨u, rfl⟩; obtain ⟨x, rfl⟩ := (kernelComplex f).cls_surjective n u
  rw [Map.onH_cls, Map.onH_cls, show f.onZ n ((inclusion f).onZ n x) =
      0 from Subtype.ext x.val.prop, map_zero]

theorem exact_map (n) : Exact (f.onH n) (delta f h n) := by
  intro v; constructor
  · obtain ⟨x, rfl⟩ := D.cls_surjective n v
    obtain ⟨z, hz⟩ := h n x.val
    rw [delta_eq f h n x z hz, deltaLift, (kernelComplex f).cls_eq_zero]; rintro ⟨a, ha⟩
    let b := z-a.val
    have hb : b ∈ C.Z n := by
      rw [C.mem_Z, map_sub, sub_eq_zero]; exact congrArg Subtype.val ha.symm
    refine ⟨C.cls n ⟨_, hb⟩, ?_⟩; rw [Map.onH_cls]; apply congrArg _; apply Subtype.ext
    change f.component n (z-a.val) = x.val; rw [map_sub, hz, show f.component n a.val = 0 from a.prop, sub_zero]
  rintro ⟨u, rfl⟩; obtain ⟨x, rfl⟩ := C.cls_surjective n u
  rw [Map.onH_cls, delta_eq f h n _ x.val rfl]; unfold deltaLift; apply (kernelComplex f).cls_eq_zero.mpr
  exact ⟨0, (map_zero _).trans (Subtype.ext (C.mem_Z.mp x.prop).symm)⟩

theorem exact_delta (n) : Exact (delta f h n) ((inclusion f).onH (n+1)) := by
  intro v; constructor
  · obtain ⟨x, rfl⟩ := (kernelComplex f).cls_surjective _ v
    rw [Map.onH_cls, C.cls_eq_zero]; rintro ⟨z, hz⟩
    change C.d n z = x.val.val at hz
    have he : f.component n z ∈ D.Z n := by
      rw [D.mem_Z, f.commutes, hz]; exact x.val.prop
    refine ⟨D.cls n ⟨_, he⟩, ?_⟩; rw [delta_eq f h n _ z rfl, deltaLift]; exact congrArg _ (Subtype.ext (Subtype.ext hz))
  rintro ⟨v, rfl⟩; obtain ⟨x, rfl⟩ := D.cls_surjective n v
  obtain ⟨z, hz⟩ := h n x.val; rw [delta_eq f h n x z hz, deltaLift, Map.onH_cls]; exact C.cls_eq_zero.mpr ⟨z, rfl⟩

theorem inclusion_injective_zero : Injective ((inclusion f).onH 0) := by
  intro a b he; obtain ⟨x, rfl⟩ := (kernelComplex f).cls_surjective 0 a; obtain ⟨y, rfl⟩ := (kernelComplex f).cls_surjective 0 b
  rw [Map.onH_cls, Map.onH_cls, C.cls_eq, C.mem_B_zero, sub_eq_zero] at he; exact congrArg _ (Subtype.ext (Subtype.ext he))

end SurjectiveMap
end Complex

end

end OAI.Topology.AlexanderSpanier

/-! ## Finite Euler characteristic arithmetic for the grading -/

namespace OAI.Topology.AlexanderSpanier

open Function LinearMap
open Module (finrank)
noncomputable section

namespace Complex
variable {k : Type} [Field k] (C : Complex k)

/-- Bounds needed to compute Euler number. -/
structure FiniteCohomology : Prop where
  finiteDimensional (i) : FiniteDimensional k (C.H i)
  eventually_trivial : ∃ n, ∀ i ≥ n, Subsingleton (C.H i)

def euler : ℤ := ∑ᶠ i : ℕ, (-1)^i * (finrank k (C.H i) : ℤ)

def partialSum (n : ℕ) : ℤ := ∑ i ∈ Finset.range n, (-1)^i * (finrank k (C.H i) : ℤ)

theorem euler_eq (n : ℕ) (h : ∀ i ≥ n, Subsingleton (C.H i)) : C.euler = C.partialSum n := by
  refine finsum_eq_sum_of_support_subset _ (fun i hi => ?_)
  change i ∈ Finset.range n; rw [Finset.mem_range]; by_contra! e
  apply hi; have := h i e; simp [Module.finrank_zero_of_subsingleton]

variable {C D : Complex k}
namespace FiniteCohomology

theorem of_injective (h : D.FiniteCohomology) (f : ∀ i, C.H i →ₗ[k] D.H i)
    (u : ∀ i, Injective (f i)) :
    C.FiniteCohomology := by
  obtain ⟨n, e⟩ := h.eventually_trivial
  exact ⟨fun i => (have := h.finiteDimensional i; FiniteDimensional.of_injective _ (u i)), n, fun i h => (have := e i h; (u i).subsingleton)⟩

theorem of_equiv (e : ∀ i, C.H i ≃ₗ[k] D.H i) : D.FiniteCohomology → C.FiniteCohomology := fun h =>
  of_injective h (fun i => (e i).toLinearMap) (fun i => (e i).injective)

end FiniteCohomology

theorem euler_equiv (e : ∀ i, C.H i ≃ₗ[k] D.H i) : C.euler = D.euler := by
  unfold euler; simp_rw [fun i => (e i).finrank_eq]

section Exact
variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module k M] [Module k N]
  [Module k P]
  (f : M →ₗ[k] N) (g : N →ₗ[k] P)

private theorem finiteDimensional_of_exact (e : Exact f g) [FiniteDimensional k M]
    [FiniteDimensional k P] :
    FiniteDimensional k N :=
  Module.Finite.of_exact (f := f) (g := g.rangeRestrict) (fun y => by rw [← e, Subtype.ext_iff]; rfl) g.surjective_rangeRestrict

private theorem subsingleton_of_exact (e : Exact f g) [Subsingleton M] [Subsingleton P] :
    Subsingleton N :=
  (show Surjective f from fun y => (e y).1 (Subsingleton.elim ..)).subsingleton

private theorem finrank_of_exact (e : Exact f g) [FiniteDimensional k N] :
    (finrank k N : ℤ) = finrank k g.range + (finrank k f.range : ℤ) := by
  have hh := g.finrank_range_add_finrank_ker
  rw [e.linearMap_ker_eq] at hh
  omega

end Exact

namespace SurjectiveMap
variable (f : Map C D) (h : ∀ n, Surjective (f.component n))

include h
variable (hk : (kernelComplex f).FiniteCohomology) (hc : C.FiniteCohomology)
  (hd : D.FiniteCohomology)

include hc hd in
theorem finiteCohomology_kernel : (kernelComplex f).FiniteCohomology := by
  obtain ⟨n, e⟩ := hc.eventually_trivial; obtain ⟨m, u⟩ := hd.eventually_trivial
  constructor
  · intro i; have := hc.finiteDimensional i
    cases i with
    | zero => exact FiniteDimensional.of_injective _ (inclusion_injective_zero f)
    | succ i => have := hd.finiteDimensional i; exact finiteDimensional_of_exact _ _ (exact_delta f h i)
  refine ⟨n+m+1, fun i hi => ?_⟩
  cases i
  · omega
  rename_i i; have := u i (by omega); have := e (i+1) (by omega); exact subsingleton_of_exact _ _ (exact_delta f h i)

include hk hd in
theorem finiteCohomology_domain : C.FiniteCohomology := by
  obtain ⟨n, e⟩ := hk.eventually_trivial; obtain ⟨m, u⟩ := hd.eventually_trivial
  exact ⟨fun i => (have := hk.finiteDimensional i; have := hd.finiteDimensional i; finiteDimensional_of_exact _ _ (exact_inclusion f h i)), n+m, fun i hi => (have := e i (by omega); have := u i (by omega); subsingleton_of_exact _ _ (exact_inclusion f h i))⟩

include hk hc in
theorem finiteCohomology_codomain : D.FiniteCohomology := by
  obtain ⟨n, e⟩ := hk.eventually_trivial; obtain ⟨m, u⟩ := hc.eventually_trivial
  exact ⟨fun i => (have := hk.finiteDimensional (i+1); have := hc.finiteDimensional i; finiteDimensional_of_exact _ _ (exact_map f h i)), n+m, fun i hi => (have := e (i+1) (by omega); have := u i (by omega); subsingleton_of_exact _ _ (exact_map f h i))⟩

include hc hd hk
private theorem partialSum_sub (n : ℕ) :
    (kernelComplex f).partialSum (n+1) + D.partialSum (n+1) - C.partialSum (n+1) =
    (-1)^n * (finrank k (delta f h n).range : ℤ) := by
  have a (i) := hk.finiteDimensional i; have b (i) := hd.finiteDimensional i; have c (i) := hc.finiteDimensional i
  induction n with
  | zero =>
    have e := finrank_of_exact _ _ (exact_inclusion f h 0); rw [finrank_range_of_inj (inclusion_injective_zero f)] at e
    simp [partialSum, e, finrank_of_exact _ _ (exact_map f h 0)]; abel
  | succ n ih =>
    unfold partialSum at *
    rw [Finset.sum_range_succ, Finset.sum_range_succ (fun i => (-1 : ℤ)^i *
          (finrank k (D.H i) : ℤ)),
      Finset.sum_range_succ (fun i => (-1 : ℤ)^i * (finrank k (C.H i) : ℤ)), finrank_of_exact _ _ (exact_inclusion f h (n+1)),
      finrank_of_exact _ _ (exact_map f h (n+1)), finrank_of_exact _ _ (exact_delta f h n)]

    rw [pow_succ]; grind

theorem euler_additive : C.euler = (kernelComplex f).euler + D.euler := by
  obtain ⟨n, e⟩ := hc.eventually_trivial; obtain ⟨m, u⟩ := hd.eventually_trivial; obtain ⟨j, v⟩ := hk.eventually_trivial
  let l := n+m+j
  rw [euler_eq C (l+1) (fun i hi => e i (by dsimp [l] at *; omega)),
      euler_eq D (l+1) (fun i hi => u i (by dsimp [l] at *; omega)),
      euler_eq (kernelComplex f) (l+1) (fun i hi => v i (by dsimp [l] at *; omega))]
  apply Eq.symm; apply sub_eq_zero.mp; rw [partialSum_sub f h hk hc hd]
  have := v (l+1) (by dsimp [l]; omega); simp [Subsingleton.elim (delta f h l).range ⊥]

end SurjectiveMap
end Complex

end

end OAI.Topology.AlexanderSpanier
