module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Scalar
public import Mathlib.Algebra.Module.Injective
public import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.SimpleModule.InjectiveProjective

/-!
# Universal coefficients

For a frame, evaluation identifies cohomology with injective
coefficients with the dual of homology; specializes to field
coefficients.
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Betti.Frame

variable (F : Frame) {G : Frame} (k : Type) [Field k]
  {A B : Type} [AddCommGroup A] [AddCommGroup B]
  {i j : ℤ}

/-! ## Compatibility with cochain scalars -/

section

variable (R : Type*) [Ring R] (A : Type) [AddCommGroup A] [Module R A]

lemma exists_compatible : ∃ _ : (F.cochain A).Scalar R, F.Compatible R A := by
  let sm (i : ℤ) : SMul R ((F.cochain A).E i) :=
    ⟨fun r x => (F.post (DistribSMul.toAddMonoidHom A r)).f i x⟩
  have h {i : ℤ} (r : R) (x : (F.cochain A).E i) : F.eval (r • x) = r • F.eval x :=
    funext fun s => F.eval_post (DistribSMul.toAddMonoidHom A r) x s
  let sc : (F.cochain A).Scalar R :=
    { inst := fun i =>
        Function.Injective.module R (F.eval (i := i) (A := A)).toAddMonoidHom F.eval.injective h
      d_smul := fun hj r x => (F.post (DistribSMul.toAddMonoidHom A r)).comm hj x }
  exact ⟨sc, ⟨h⟩⟩

end

/-! ## Universal coefficient theorem -/

section
variable (R : Type) [CommRing R]

private lemma factor_of_injective {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] [Module R A] [Module.Injective R A]
    (f : M →ₗ[R] N) (g : M →ₗ[R] A) (h : f.ker ≤ g.ker) :
    ∃ l : N →ₗ[R] A, ∀ x, l (f x) = g x := by
  obtain ⟨l,hl⟩ := Module.Injective.out
    (f.range.subtype.comp f.quotKerEquivRange.toLinearMap)
    (Subtype.val_injective.comp f.quotKerEquivRange.injective)
    (f.ker.liftQ g h)
  exact ⟨l, fun x => hl (f.ker.mkQ x)⟩

variable [Module R A] [(F.cochain A).Scalar R] [F.Compatible R A] [Module.Injective R A]

lemma evalH_injective_of_injective (h : i+j=0) :
    Function.Injective (F.evalH R (A := A) h) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a ha
  obtain ⟨x,hx,rfl⟩ := Cx.cl_surj a
  have e : i-1+1=i := by omega
  let b : (F.gen i →₀ R) →ₗ[R] (F.gen (i-1) →₀ R) :=
    { F.boundary e with map_smul' := F.boundary_smul e }
  obtain ⟨l,hl⟩ := factor_of_injective R b (F.evalL R x) (by
    intro c hc
    rw [LinearMap.mem_ker, ← F.evalH_cycleClass R h hx ((F.isCycle_iff e _).mpr hc),
      ha, LinearMap.zero_apply])
  obtain ⟨y,rfl⟩ := (F.evalL_bijective R).2 l
  have : (F.cochain A).d e y = x :=
    (F.evalL_bijective R).1 (LinearMap.ext fun c =>
      (F.evalL_boundary R e y c).symm.trans (hl c))
  rw [← this, Cx.cl_d]

lemma evalH_surjective_of_injective (h : i+j=0) :
    Function.Surjective (F.evalH R (A := A) h) := by
  intro a
  let Z : Submodule R (F.gen i →₀ R) :=
    { carrier := {c | F.IsCycle c}
      zero_mem' := F.isCycle_zero
      add_mem' := IsCycle.add
      smul_mem' := fun r _ => IsCycle.smul r }
  let cl : Z →ₗ[R] (F.chain R).H j :=
    { toFun := fun c => F.cycleClass h c.val
      map_add' := fun c d => F.cycleClass_add h c.property d.property
      map_smul' := fun r c => F.cycleClass_smul h r c.property }
  obtain ⟨l,hl⟩ := Module.Injective.out (X := Z) (Y := F.gen i →₀ R)
    (R := R) Z.subtype Subtype.val_injective (a.comp cl)
  obtain ⟨x,rfl⟩ := (F.evalL_bijective R).2 l
  have e (c : F.gen i →₀ R) (hc : F.IsCycle c) :
      F.evalL R x c = a (F.cycleClass h c) := hl ⟨c,hc⟩
  have hx : (F.cochain A).Cycle x := by
    apply (F.evalL_bijective R).1
    refine LinearMap.ext fun d => ?_
    have hd := F.isCycle_boundary rfl d
    rw [map_zero, LinearMap.zero_apply, ← F.evalL_boundary, e _ hd,
      (F.cycleClass_eq_zero h rfl hd).mpr ⟨d,rfl⟩, map_zero]
  refine ⟨(F.cochain A).cl x, LinearMap.ext fun b => ?_⟩
  obtain ⟨c,hc,rfl⟩ := F.cycleClass_surj h b
  exact (F.evalH_cycleClass R h hx hc).trans (e c hc)

end

section
variable [Module k A] [(F.cochain A).Scalar k] [F.Compatible k A]

lemma evalH_bijective (h : i+j=0) :
    Function.Bijective (F.evalH k (A := A) h) := by
  have := Module.injective_of_isSemisimpleRing k A
  exact ⟨F.evalH_injective_of_injective k h, F.evalH_surjective_of_injective k h⟩

variable (A) in
/-- The universal coefficient isomorphism for vector spaces. -/
def uct (h : i+j=0) : (F.cochain A).H i ≃ₗ[k] ((F.chain k).H j →ₗ[k] A) :=
  LinearEquiv.ofBijective _ (F.evalH_bijective k h)

@[simp] lemma uct_apply (h : i+j=0) (a : (F.cochain A).H i) :
    F.uct k A h a = F.evalH k h a := rfl

end

section
variable [(F.cochain k).Scalar k] [F.Compatible k k]

lemma finite_iff (h : i+j=0) :
    Module.Finite k ((F.cochain k).H i) ↔ Module.Finite k ((F.chain k).H j) := by
  refine Iff.trans ?_ (Module.finite_dual_iff k)
  exact ⟨fun _ => Module.Finite.equiv (F.uct k k h),
    fun _ => Module.Finite.equiv (F.uct k k h).symm⟩

lemma finrank_eq (h : i+j=0) :
    Module.finrank k ((F.cochain k).H i) = Module.finrank k ((F.chain k).H j) :=
  (F.uct k k h).finrank_eq.trans Subspace.dual_finrank_eq

lemma evalH_flip_injective (h : i+j=0) :
    Function.Injective (F.evalH k (A := k) h).flip :=
  (F.uct k k h).dualMap.injective.comp (Module.eval_apply_injective k)

lemma evalH_flip_bijective (h : i+j=0) [Module.Finite k ((F.cochain k).H i)] :
    Function.Bijective (F.evalH k (A := k) h).flip :=
  ⟨F.evalH_flip_injective k h,
    LinearMap.flip_surjective_iff₁.mpr (F.evalH_bijective k h).1⟩

end

lemma subsingleton_iff (h : i+j=0) :
    Subsingleton ((F.cochain k).H i) ↔ Subsingleton ((F.chain k).H j) := by
  obtain ⟨_,_⟩ := F.exists_compatible k k
  exact (F.uct k k h).toEquiv.subsingleton_congr.trans (Module.subsingleton_dual_iff k)

namespace Hom

variable {F} (f : F ⟶ G)

lemma uct_dual [(F.cochain k).Scalar k] [F.Compatible k k]
    [(G.cochain k).Scalar k] [G.Compatible k k] (h : i+j=0) :
    (((f.chainMap k).HLinear (f.chainMap_linear k) j).dualMap ∘ (G.uct k k h).toEquiv) =
      ((F.uct k k h).toEquiv ∘ (f.pull k).H i) :=
  funext fun _ => LinearMap.ext fun _ => evalH_map ..

lemma pull_H_injective_iff (h : i+j=0) :
    Function.Injective ((f.pull k).H i) ↔ Function.Surjective ((f.chainMap k).H j) := by
  obtain ⟨_,_⟩ := F.exists_compatible k k
  obtain ⟨_,_⟩ := G.exists_compatible k k
  rw [← (F.uct k k h).toEquiv.comp_injective, ← f.uct_dual k h,
    Equiv.injective_comp, LinearMap.dualMap_injective_iff]; rfl

lemma pull_H_surjective_iff (h : i+j=0) :
    Function.Surjective ((f.pull k).H i) ↔ Function.Injective ((f.chainMap k).H j) := by
  obtain ⟨_,_⟩ := F.exists_compatible k k
  obtain ⟨_,_⟩ := G.exists_compatible k k
  rw [← (F.uct k k h).toEquiv.comp_surjective, ← f.uct_dual k h,
    Equiv.surjective_comp, LinearMap.dualMap_surjective_iff]; rfl

lemma pull_H_bijective_iff (h : i+j=0) :
    Function.Bijective ((f.pull k).H i) ↔ Function.Bijective ((f.chainMap k).H j) := by
  rw [Function.Bijective, Function.Bijective, f.pull_H_injective_iff k h,
    f.pull_H_surjective_iff k h, and_comm]

lemma pull_qiso_iff : (f.pull k).Qiso ↔ (f.chainMap k).Qiso :=
  ⟨fun hf j => (f.pull_H_bijective_iff k (neg_add_cancel j)).mp (hf _),
   fun hf i => (f.pull_H_bijective_iff k (add_neg_cancel i)).mpr (hf _)⟩

end Hom

/-! ## Detection by cycles -/

section

variable [Module k A]
local notation "sm" => (AddMonoidHom.smul.flip : A →+ k →+ A)

lemma cycleEval_ext {x y : (F.cochain A).H i}
    (h : ∀ c, F.IsCycle c → F.cycleEval sm c x = F.cycleEval sm c y) :
    x = y := by
  obtain ⟨_,_⟩ := F.exists_compatible k A
  apply (F.evalH_bijective k (add_neg_cancel i)).1
  refine LinearMap.ext fun b => ?_
  obtain ⟨c,hc,rfl⟩ := F.cycleClass_surj (add_neg_cancel i) b
  rw [evalH_def, evalH_def, pairH_cycleClass _ _ _ _ hc, pairH_cycleClass _ _ _ _ hc]
  exact h c hc

lemma exists_cycleEval_ne_zero {x : (F.cochain A).H i} (hx : x ≠ 0) :
    ∃ c, F.IsCycle c ∧ F.cycleEval sm c x ≠ 0 := by
  by_contra! h
  exact hx (F.cycleEval_ext k (fun c hc => by rw [h c hc, map_zero]))

end

section
variable (R : Type) [CommRing R] [Module R A]
local notation "sm" => (AddMonoidHom.smul.flip : A →+ R →+ A)

lemma cycleEval_post [Module R B] (l : A →ₗ[R] B)
    {c : F.gen i →₀ R} (hc : F.IsCycle c) (x : (F.cochain A).H i) :
    F.cycleEval AddMonoidHom.smul.flip c ((F.post l.toAddMonoidHom).H i x) =
      l (F.cycleEval sm c x) := by
  simpa [coeff_id] using (F.map_cycleEval sm AddMonoidHom.smul.flip l.toAddMonoidHom
    (AddMonoidHom.id R) l.toAddMonoidHom (fun _ _ => l.map_smul ..) hc x).symm

lemma evalH_post [Module R B] [(F.cochain A).Scalar R] [F.Compatible R A]
    [(F.cochain B).Scalar R] [F.Compatible R B] (l : A →ₗ[R] B)
    (h : i+j=0) (x : (F.cochain A).H i) (b : (F.chain R).H j) :
    F.evalH R h ((F.post l.toAddMonoidHom).H i x) b = l (F.evalH R h x b) := by
  obtain ⟨c,hc,rfl⟩ := F.cycleClass_surj h b
  rw [evalH_def, evalH_def, pairH_cycleClass _ _ _ _ hc, pairH_cycleClass _ _ _ _ hc,
    F.cycleEval_post R l hc]

end

lemma exists_cycleEval_on [(F.cochain k).Scalar k] [F.Compatible k k]
    {V : Type*} [AddCommGroup V] [Module k V] [Module.Finite k V]
    (f : V →ₗ[k] (F.cochain k).H i) (hf : Function.Injective f) (l : V →ₗ[k] k) :
    ∃ c : F.gen i →₀ k, F.IsCycle c ∧
      ∀ a, F.cycleEval AddMonoidHom.smul.flip c (f a) = l a := by
  have : Function.Injective ((F.evalH k (add_neg_cancel i)).comp f) :=
    (F.evalH_bijective k _).1.comp hf
  obtain ⟨b,rfl⟩ := LinearMap.flip_surjective_iff₁.mpr this l
  obtain ⟨c,hc,rfl⟩ := F.cycleClass_surj (add_neg_cancel i) b
  refine ⟨c,hc,fun a => ?_⟩
  rw [LinearMap.flip_apply, LinearMap.comp_apply, evalH_def, pairH_cycleClass _ _ _ _ hc]

lemma exists_cycleEval_of_finite [(F.cochain k).Scalar k] [F.Compatible k k]
    [Module.Finite k ((F.cochain k).H i)] (l : (F.cochain k).H i →ₗ[k] k) :
    ∃ c : F.gen i →₀ k, F.IsCycle c ∧
      ∀ a, F.cycleEval AddMonoidHom.smul.flip c a = l a := by
  exact F.exists_cycleEval_on k LinearMap.id Function.injective_id l

variable [Module k A]

lemma post_H_ext {x y : (F.cochain A).H i}
    (h : ∀ l : A →ₗ[k] k,
      (F.post l.toAddMonoidHom).H i x = (F.post l.toAddMonoidHom).H i y) :
    x = y := by
  apply F.cycleEval_ext k
  intro c hc
  apply Module.eval_apply_injective k
  refine LinearMap.ext fun l => ?_
  rw [Module.Dual.eval_apply, Module.Dual.eval_apply, ← F.cycleEval_post k l hc,
    ← F.cycleEval_post k l hc, h l]

namespace Hom

variable {F} (f : F ⟶ G)

lemma pull_H_injective_extend (h : Function.Injective ((f.pull k).H i)) :
    Function.Injective ((f.pull A).H i) := by
  obtain ⟨_,_⟩ := F.exists_compatible k A
  obtain ⟨_,_⟩ := G.exists_compatible k A
  intro x y e
  apply (G.evalH_bijective k (add_neg_cancel i)).1
  refine LinearMap.ext fun b => ?_
  obtain ⟨b,rfl⟩ := (f.pull_H_injective_iff k (add_neg_cancel i)).mp h b
  rw [evalH_map, evalH_map, e]

lemma pull_H_surjective_extend (h : Function.Surjective ((f.pull k).H i)) :
    Function.Surjective ((f.pull A).H i) := by
  obtain ⟨_,_⟩ := F.exists_compatible k A
  obtain ⟨_,_⟩ := G.exists_compatible k A
  intro x
  have e := add_neg_cancel i
  have := Module.injective_of_isSemisimpleRing k A
  obtain ⟨l,hl⟩ := Module.Injective.out ((f.chainMap k).HLinear (f.chainMap_linear k) (-i))
    ((f.pull_H_surjective_iff k e).mp h) (F.evalH k e x)
  obtain ⟨y,rfl⟩ := (G.evalH_bijective k e).2 l
  exact ⟨y, (F.evalH_bijective k e).1 (LinearMap.ext fun b =>
    (evalH_map k f e y b).symm.trans (hl b))⟩

lemma pull_H_bijective_extend (h : Function.Bijective ((f.pull k).H i)) :
    Function.Bijective ((f.pull A).H i) :=
  ⟨f.pull_H_injective_extend k h.1, f.pull_H_surjective_extend k h.2⟩

lemma pull_qiso_extend (h : (f.pull k).Qiso) : (f.pull A).Qiso :=
  fun i => f.pull_H_bijective_extend k (h i)

end Hom

end OAI.NumberTheory.Transcendence.Betti.Frame
