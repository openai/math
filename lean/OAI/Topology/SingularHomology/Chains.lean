/-
Parts adapted from Mathlib.AlgebraicTopology.AlternatingFaceMapComplex.
Copyright (c) 2021 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou, Adam Topaz, Johan Commelin
This file was modified.
-/
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Homotopy.Contractible
import OAI.Analysis.FunctionSimplex
import OAI.Topology.SingularHomology.ExactSequence

/-!
Singular chains are finite linear combinations of continuous simplices. The boundary is the
alternating sum of face restrictions.
-/

/-!
## Singular chains

The chain group is free over the coefficient ring on all continuous maps from the
closed standard simplex. Cancellation in the square of the boundary adapts Mathlib's
`AlternatingFaceMapComplex.d_squared` by splitting the two sums over faces.
-/

namespace OAI.Topology.SingularHomology

open Set Function _root_.Topology
noncomputable section
variable (R X Y Z : Type*) [CommRing R] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

abbrev Simplex (n : ℕ) := ↥(Analysis.FunctionSimplex.stdSimplex ℝ (Fin (n+1)))

abbrev SingularSimplex n := C(Simplex n, X)

abbrev Chains (n) := (SingularSimplex X n) →₀ R

variable {m n : ℕ}

def facet (i : Fin (n+2)) : C(Simplex n, Simplex (n+1)) :=
  ⟨_, Analysis.FunctionSimplex.stdSimplex.continuous_map i.succAbove⟩

abbrev vertex (i : Fin (n+1)) : Simplex n := Analysis.FunctionSimplex.stdSimplex.vertex i

lemma facet_vertex (i : Fin (n+2)) j : facet i (vertex j) = vertex (i.succAbove j) :=
  Analysis.FunctionSimplex.stdSimplex.map_vertex ..

lemma facet_facet {i j : Fin (n+2)} (h : j ≤ i) :
     (facet j.castSucc).comp (facet i) = (facet i.succ).comp (facet j) := by
 have hh : j.castSucc.succAbove ∘ i.succAbove = i.succ.succAbove ∘ j.succAbove := by
   funext l; have : l.succ.val = l.castSucc.val+1 := rfl; by_cases t : l.castSucc < j
   · rw [Function.comp_apply, Function.comp_apply, Fin.succAbove_of_castSucc_lt _ _ (t.trans_le h),
         Fin.succAbove_of_castSucc_lt _ _ t, Fin.succAbove_castSucc_of_lt _ _ t,
         Fin.succAbove_succ_of_le _ _ (le_trans t.le h)]
   by_cases u : l.castSucc < i
   · rw [comp_apply, comp_apply, Fin.succAbove_of_castSucc_lt _ _ u, Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt t), Fin.succAbove_castSucc_of_le _ _ (le_of_not_gt t), Fin.succAbove_succ_of_le _ _ (by omega)]; rfl
   rw [comp_apply, comp_apply, Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt u),
       Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt t), Fin.succAbove_castSucc_of_le _ _
       (by omega), Fin.succAbove_succ_of_lt _ _ (by omega)]
 apply ContinuousMap.ext; intro x; change Analysis.FunctionSimplex.stdSimplex.map _ (Analysis.FunctionSimplex.stdSimplex.map _ x) = Analysis.FunctionSimplex.stdSimplex.map _ (Analysis.FunctionSimplex.stdSimplex.map _ x); rw [Analysis.FunctionSimplex.stdSimplex.map_comp_apply, Analysis.FunctionSimplex.stdSimplex.map_comp_apply, hh]

namespace AlternatingSum
variable {M : Type*} [AddCommGroup M] [Module R M]

theorem sum_eq_zero (F : Fin (n+3) → Fin (n+2) → M) (h : ∀ j i : Fin (n+2), j ≤ i → F j.castSucc i =
      F i.succ j) :
     ∑ j, (-1 : R)^j.val • (∑ i, (-1 : R)^i.val • F j i) = 0 := by
 simp_rw [Finset.smul_sum]; rw [Finset.sum_comm, ← Finset.sum_product']
 let S : Finset (Fin (n+2) × Fin (n+3)) := { ij | ij.2.val ≤ ij.1.val }
 rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
     ← Finset.sum_neg_distrib]
 let g : ∀ ij : Fin (n+2) × Fin (n+3), ij ∈ S → Fin (n+2) × Fin (n+3) := fun ij h =>
   (Fin.castLT ij.2 (lt_of_le_of_lt (Finset.mem_filter.mp h).2 ij.1.isLt), ij.1.succ)
 apply Finset.sum_bij g
 · intro p t; simp only [S, g, Finset.mem_compl, Finset.mem_filter_univ, Fin.val_castLT, Fin.val_succ] at t ⊢; omega
 · rintro ⟨i, j⟩ v ⟨a, b⟩ w e; have i₁ := congrArg (fun p : Fin (n+2)×Fin (n+3) => p.2.val) e; have i₂ := congrArg (fun p : Fin (n+2)×Fin (n+3) => p.1.val) e; simp [g] at i₁ i₂; rw [Fin.ext i₁, Fin.ext i₂]
 · rintro ⟨i, j⟩ t; simp [S] at t; refine ⟨(⟨j.val-1, by omega⟩, i.castSucc), ?_, ?_⟩
   · simp [S]; omega
   · apply Prod.ext; rfl; exact Fin.ext (by simp only [g, Fin.val_succ]; omega)
 · rintro ⟨i, j⟩ t; specialize h (g (i, j) t).1 i (by exact (Finset.mem_filter.mp t).2); rw [show (g (i, j) t).1.castSucc = j from Fin.ext rfl] at h
   simp only [g] at *; rw [h, smul_smul, smul_smul]; simp [pow_succ, mul_comm]

end AlternatingSum
namespace Chains
variable {X Y R Z}

def generator (f : SingularSimplex X n) : Chains R X n := Finsupp.single f 1

def linearExtend {M : Type*} [AddCommGroup M] [Module R M] (f : SingularSimplex X n→ M) :
    Chains R X n →ₗ[R] M :=
  Finsupp.linearCombination R f

@[simp] lemma linearExtend_generator {M : Type*} [AddCommGroup M] [Module R M]
    (g : SingularSimplex X n → M) (x : SingularSimplex X n) :
    linearExtend g (generator (R := R) x) = g x := by
  simp [linearExtend, generator]

@[elab_as_elim] lemma induction (x : Chains R X n) {p : Chains R X n→Prop} (z : p 0)
    (add : ∀ x y, p x→p y→p (x+y)) (unit : ∀ (f : SingularSimplex X n) (r : R),
        p (r • generator (R := R) f)) : p x := by
 induction x using Finsupp.induction_linear with
 | zero=> exact z
 | add x y hx hy=> exact add x y hx hy
 | single f r=> simpa [generator,Finsupp.smul_single] using unit f r

lemma hom_ext {M : Type*} [AddCommGroup M] [Module R M] {f g : Chains R X n →ₗ[R] M}
   (h : ∀ t, f (generator t) = g (generator t)) : f = g := by
 apply LinearMap.ext; intro x; induction x using induction with
 | z=> simp
 | add x y u v=> rw [map_add,map_add,u,v]
 | unit t r=> rw [map_smul,map_smul,h]

variable (R)

def boundary (n) : Chains R X (n+1) →ₗ[R] Chains R X n :=
  linearExtend fun f=>∑ i, (-1 : R) ^ i.val • (generator (f.comp (facet i)))

@[simp] lemma boundary_generator (f : SingularSimplex X (n+1)) :
    boundary R n (generator f)=∑ i, (-1 : R) ^ i.val • generator (f.comp (facet i)) := by
  simp [boundary]

def complex : Complex R where
 M := Chains R X
 d := boundary R
 d_sq n x := by
   refine DFunLike.congr_fun (show (boundary R n).comp (boundary (X := X) R (n+1)) = 0 from hom_ext ?_) x; intro t; rw [LinearMap.comp_apply, boundary_generator, map_sum, LinearMap.zero_apply]; simp_rw [map_smul, boundary_generator]; refine AlternatingSum.sum_eq_zero R (fun i j => _) ?_; intro i j h; simp only [ContinuousMap.comp_assoc, facet_facet h]

variable (f : C(X, Y))

def push (n) : Chains R X n →ₗ[R] Chains R Y n := linearExtend (fun g => generator (f.comp g))

@[simp] lemma push_generator (t : SingularSimplex X n) :
    push R f n (generator t) = generator (f.comp t) := by
  simp [push]

lemma push_boundary (n x) : push R f n (boundary R n x) = boundary R n (push R f (n+1) x) := by
 refine DFunLike.congr_fun (show (push R f n).comp (boundary R n) = (boundary R n).comp (push R f (n+1)) from hom_ext ?_) x; intro t; simp [LinearMap.comp_apply, map_sum, ContinuousMap.comp_assoc]

end Chains
open Chains

abbrev singularComplex := Chains.complex (X := X) R

abbrev Homology (n) := (singularComplex R X).Homology n

variable {X Y Z}

def inducedMap (f : C(X, Y)) : ChainMap (singularComplex R X) (singularComplex R Y) :=
  ⟨push R f, push_boundary R f⟩

lemma inducedMap_comp (f : C(X, Y)) (g : C(Y, Z)) :
    inducedMap R (g.comp f) = (inducedMap R g).comp (inducedMap R f) := by
 apply ChainMap.ext; funext n; change push R (g.comp f) n = (push R g n).comp (push R f n); apply hom_ext; simp [ContinuousMap.comp_assoc]

lemma inducedMap_id (X : Type*) [TopologicalSpace X] :
    inducedMap R (ContinuousMap.id X) = ChainMap.id (singularComplex R X) := by
 apply ChainMap.ext; funext n; change push R (ContinuousMap.id X) n = LinearMap.id; apply hom_ext; simp

end

end OAI.Topology.SingularHomology

/-! ## Geometric support of a singular chain -/

namespace OAI.Topology.SingularHomology

open Set Function _root_.Topology Chains
noncomputable section
variable (R : Type*) [CommRing R] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n : ℕ}
namespace Chains

abbrev supported {n} (S : Set (SingularSimplex X n)) : Submodule R (Chains R X n) :=
  Finsupp.supported R R S

variable {R} {S T : Set (SingularSimplex X n)}

lemma generator_mem_supported {t} (h : t ∈ S) : generator (R := R) t ∈ supported R S :=
  Finsupp.single_mem_supported R 1 h

lemma supported_le {M : Submodule R (Chains R X n)} (h : ∀ f ∈ S, generator f ∈ M) :
    supported R S ≤ M := by
 rw [supported, Finsupp.supported_eq_span_single]; apply Submodule.span_le.mpr; rintro _ ⟨f, t, rfl⟩; exact h f t

lemma supported_union : supported R (S∪T) = supported R S ⊔ supported R T :=
  Finsupp.supported_union ..

variable (A B : Set X)

def simplicesIn (n) : Set (SingularSimplex X n) := { f | ∀ t, f t∈ A }

variable (R)

def supportedComplex : Subcomplex (singularComplex R X) where
 chains n := supported R (simplicesIn A n)
 d_mem n _ := by
   apply supported_le (M := (supported R (simplicesIn A n)).comap (boundary R n)); intro f z
   change boundary R n (generator f) ∈ supported R (simplicesIn A n); rw [boundary_generator]
   exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (generator_mem_supported (by intro t; exact z _)))

abbrev supportedIn (n) : Submodule R (Chains R X n) := (supportedComplex R A).chains n

variable {A B R}

lemma supportedComplex_mono {R : Type*} [CommRing R] (e : A ⊆ B) :
    supportedComplex R A ≤ supportedComplex R B := by
 intro n; apply Finsupp.supported_mono; intro f z t; exact e (z t)

lemma supportedComplex_inter :
    supportedComplex R (A∩B) = supportedComplex R A ⊓ supportedComplex R B := by
 apply Subcomplex.ext; funext n; change supported R _ = supported R _ ⊓ supported R _; rw [supported, ← Finsupp.supported_inter]; congr 1; ext f; simp [simplicesIn, forall_and]

lemma mem_supportedIn_univ (x : Chains R X n) : x ∈ supportedIn R univ n := by
 change x∈supported R _; rw [simplicesIn,show {f : SingularSimplex X n | ∀ t, f t∈ (Set.univ:Set X)}= univ by simp]; simp [supported]

variable (x : Chains R X n)

def geometricSupport : Set X := ⋃ f ∈ x.support, range f

lemma isCompact_geometricSupport : IsCompact (geometricSupport x) :=
  x.support.finite_toSet.isCompact_biUnion (fun f _ => isCompact_range f.continuous)

lemma mem_supportedIn : x ∈ supportedIn R A n ↔ geometricSupport x ⊆ A := by
 change x ∈ supported R _ ↔ _
 rw [Finsupp.mem_supported]; simp only [geometricSupport, iUnion_subset_iff, Set.range_subset_iff]
 exact ⟨fun k f h t => k h t, fun k f h => k f h⟩

variable (R) (f : C(X, Y))

lemma push_supportedIn {U : Set Y} (k : MapsTo f A U) (n) :
    supportedIn R A n ≤ (supportedIn R U n).comap (push R f n) := by
 apply supported_le; intro c l
 change push R f n (generator c) ∈ supported R _; rw [push_generator]; exact generator_mem_supported (fun t => k (l t))

lemma injective_push (h : Injective f) (n) : Injective (push R f n) := by
 rw [show push R f n = Finsupp.lmapDomain R R (fun t => f.comp t) from hom_ext (fun t => by rw [push_generator]; simp [generator])]; apply Finsupp.mapDomain_injective; intro a b l; exact ContinuousMap.ext fun t => h (DFunLike.congr_fun l t)

lemma exists_simplex_lift (e : IsInducing f) {U : Set Y} (c : SingularSimplex Y n)
    (w : ∀ t, c t ∈ U) (t : U ⊆ f '' A) :
    ∃ d : SingularSimplex X n, (∀ t, d t ∈ A) ∧ f.comp d = c := by
 choose d hd a using (fun s => t (w s)); refine ⟨⟨d, e.continuous_iff.mpr ?_⟩, hd, ContinuousMap.ext a⟩; rw [show f ∘ d = c from funext a]; exact c.continuous

lemma map_supportedIn (e : IsInducing f) :
    (supportedIn R A n).map (push R f n) = supportedIn R (f '' A) n := by
 apply le_antisymm (Submodule.map_le_iff_le_comap.mpr (push_supportedIn R f (mapsTo_image ..) n)); apply supported_le; intro c h; obtain ⟨t, b, rfl⟩ := exists_simplex_lift f e c h (subset_refl (f '' A)); exact ⟨_, generator_mem_supported b, push_generator R f t⟩

lemma supportedIn_preimage {B : Set Y} (i : IsEmbedding f) (x : Chains R X n)
    (h : push R f n x ∈ supportedIn R B n) :
    x ∈ supportedIn R (f ⁻¹' B) n := by
 obtain ⟨y, h, v⟩ : push R f n x ∈ (supportedIn R (f ⁻¹' B) n).map (push R f n) := by
   rw [map_supportedIn R f i.isInducing, image_preimage_eq_inter_range]; exact (show push R f n x ∈ (supportedComplex R (B∩range f)).chains n from by rw [supportedComplex_inter]; exact ⟨h, push_supportedIn R f (fun _ _ => mem_range_self _) n (mem_supportedIn_univ x)⟩)
 exact injective_push R f i.injective n v ▸ h

variable (A)

def inclusion : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩

lemma push_inclusion_mem (x : Chains R A n) : push R (inclusion A) n x ∈ supportedIn R A n :=
  push_supportedIn R (inclusion A) (fun _ _ => Subtype.property _) n (mem_supportedIn_univ x)

lemma range_push_inclusion : LinearMap.range (push R (inclusion A) n) = supportedIn R A n := by
 have h : supportedIn R (univ : Set A) n=⊤:= eq_top_iff.mpr (fun x _ => mem_supportedIn_univ x); rw [← Submodule.map_top, ← h, map_supportedIn R _ IsInducing.subtypeVal, image_univ, show range (inclusion A) = A from Subtype.range_coe_subtype]

def subspaceMap : ChainMap (singularComplex R (↥A)) (supportedComplex R A).complex :=
 ⟨fun n => (push R (inclusion A) n).codRestrict _ (push_inclusion_mem R A),
     fun n x => Subtype.ext (push_boundary R (inclusion A) n x)⟩

lemma bijective_subspaceMap (n : ℕ) : Bijective ((subspaceMap R A).f n) := by
 constructor; intro x y h; exact injective_push R _ (show Injective (inclusion A) from Subtype.val_injective) n (congrArg Subtype.val h)
 intro x; have h : x.val ∈ supportedIn R A n := x.property; erw [← range_push_inclusion] at h; obtain ⟨c, h⟩ := h; exact ⟨c, Subtype.ext h⟩

lemma quasiIso_subspaceMap : (subspaceMap R A).QuasiIso :=
  (subspaceMap R A).quasiIso_of_bijective (bijective_subspaceMap R A)

theorem inclusion_comp_subspaceMap :
    (supportedComplex R A).inclusion.comp (subspaceMap R A) = inducedMap R (inclusion A) :=
  ChainMap.ext rfl

end Chains
end

end OAI.Topology.SingularHomology

namespace OAI.Topology.SingularHomology

open Set Function _root_.Topology unitInterval Chains
noncomputable section
namespace SimplexCone
variable {n : ℕ}

private lemma mem_simplex (t : I) (x : Simplex n) :
    (Fin.cons (t : ℝ) (fun i => (1-(t : ℝ))* x i) : Fin (n+2) → ℝ) ∈
      Analysis.FunctionSimplex.stdSimplex ℝ (Fin (n+2)) := by
 refine ⟨?_, ?_⟩
 · intro i; induction i using Fin.cases with
   | zero=> exact t.2.1
   | succ i=> simp only [Fin.cons_succ]; exact mul_nonneg (unitInterval.one_minus_nonneg t) (Analysis.FunctionSimplex.stdSimplex.zero_le x _)
 rw [Fin.sum_univ_succ]; simp [← Finset.mul_sum]

def parametrize (n) : C(I× Simplex n, Simplex (n+1)) where
 toFun p := ⟨_, mem_simplex p.1 p.2⟩
 continuous_toFun := by
   apply Continuous.subtype_mk; apply Continuous.finCons
   · exact continuous_subtype_val.comp continuous_fst
   apply continuous_pi; intro i; refine Continuous.mul (continuous_const.sub (continuous_subtype_val.comp continuous_fst)) ((continuous_apply i).comp ?_); exact continuous_subtype_val.comp continuous_snd

lemma parametrize_zero (t x) : parametrize n (t, x) 0 = (t : ℝ) := rfl

lemma parametrize_succ (t x j) : parametrize n (t, x) j.succ = (1-(t : ℝ))*x j := by
  change Fin.cons (t : ℝ) (α := fun _ => ℝ) (fun i => (1-(t : ℝ))*x i) j.succ = _; simp

lemma height_eq {t s : I} {x y : Simplex n} (h : parametrize n (t, x) = parametrize n (s, y)) :
    t = s :=
  Subtype.ext (DFunLike.congr_fun h 0)

lemma isQuotientMap (n) : IsQuotientMap (parametrize n) := by
 refine .of_surjective_continuous ?_ (map_continuous _); intro z; let t : I := ⟨z 0, Analysis.FunctionSimplex.mem_Icc_of_mem_stdSimplex z.property 0⟩
 have s : ∑ i : Fin (n+1), z i.succ = 1-(t : ℝ) := by
   have h := Analysis.FunctionSimplex.stdSimplex.sum_eq_one z; rw [Fin.sum_univ_succ] at h; change _ = 1-z 0; linarith
 have u := (unitInterval.one_minus_nonneg t); by_cases v : 1-(t : ℝ) = 0
 · refine ⟨(t, vertex 0), DFunLike.ext _ _ (fun i => Fin.cases rfl (fun j => ?_) i)⟩; rw [parametrize_succ, v, zero_mul]; apply le_antisymm (Analysis.FunctionSimplex.stdSimplex.zero_le z _); exact (Finset.single_le_sum (fun i (_ : i ∈ Finset.univ) => Analysis.FunctionSimplex.stdSimplex.zero_le z i.succ) (Finset.mem_univ j)).trans (s.trans v).le
 let x : Simplex n := ⟨fun i => z i.succ/(1-(t : ℝ)), fun i => div_nonneg (Analysis.FunctionSimplex.stdSimplex.zero_le z _) u, by simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, s, mul_inv_cancel₀ v]⟩; refine ⟨(t, x), DFunLike.ext _ _ (fun i => Fin.cases rfl (fun j => ?_) i)⟩; rw [parametrize_succ]; exact mul_div_cancel₀ (z j.succ) v

lemma facet_apply_self (i : Fin (n+2)) x : facet i x i = 0 := by
 change Analysis.FunctionSimplex.stdSimplex.map _ x i = 0; simp [FunOnFinite.linearMap_apply_apply, Fin.succAbove_ne]

lemma facet_apply_succAbove (i : Fin (n+2)) x j : facet i x (i.succAbove j) = x j := by
 change Analysis.FunctionSimplex.stdSimplex.map _ x _ = x j; simp [FunOnFinite.linearMap_apply_apply, Finset.filter_eq']

lemma facet_zero_eq_base (x : Simplex n) : facet 0 x = parametrize n (0, x) := by
 apply DFunLike.ext; intro i; obtain rfl|⟨j,rfl⟩:= Fin.eq_self_or_eq_succAbove 0 i; exact facet_apply_self ..; rw [facet_apply_succAbove,Fin.succAbove_zero_apply,parametrize_succ]; simp

lemma at_one (x : Simplex n) : parametrize n (1, x) = vertex 0 := by
 apply DFunLike.ext; intro i; cases i using Fin.cases with
 | zero=> rfl
 | succ i=> rw [parametrize_succ]; simp only [vertex,Analysis.FunctionSimplex.stdSimplex.vertex_coe]; simp

lemma facet_parametrize (i : Fin (n+2)) (t : I) x :
    facet i.succ (parametrize n (t, x)) = parametrize (n+1) (t, facet i x) := by
 apply DFunLike.ext; intro k; cases k using Fin.cases with
 | zero=> nth_rw 1 [← Fin.succ_succAbove_zero i]; rw [facet_apply_succAbove]; rfl
 | succ k=>
   rw [parametrize_succ]; obtain rfl|⟨j,rfl⟩:= Fin.eq_self_or_eq_succAbove i k
   · rw [facet_apply_self, facet_apply_self, mul_zero]
   rw [facet_apply_succAbove, ← Fin.succ_succAbove_succ, facet_apply_succAbove, parametrize_succ]

end SimplexCone
open SimplexCone
variable (R : Type*) [CommRing R] {X : Type*} [TopologicalSpace X] {n : ℕ}
namespace Chains

def augment : Chains R X 0 →ₗ[R] R := linearExtend (fun _ => (1 : R))

@[simp] lemma augment_generator (g : SingularSimplex X 0) : augment R (generator g) = 1 := by
  simp [augment]

@[simp] lemma augment_boundary (x : Chains R X 1) : augment R (boundary R 0 x) = 0 :=
  DFunLike.congr_fun (show (augment R).comp (boundary (X := X) R 0) = 0 from hom_ext
      (fun t => by simp [Fin.sum_univ_two])) x

abbrev Contraction (x : X) := ContinuousMap.Homotopy (ContinuousMap.id X) (ContinuousMap.const X x)

variable {w : X} (H : Contraction w) (t : SingularSimplex X n)

private def coneParam : C(I×Simplex n, X) :=
  H.toContinuousMap.comp (ContinuousMap.prodMk ContinuousMap.fst (t.comp .snd))

private lemma coneParam_factors : FactorsThrough (coneParam H t) (parametrize n) := by
 rintro ⟨s, x⟩ ⟨t', y⟩ u; obtain rfl := height_eq u; change H (s, t x) = H (s, t y); by_cases v : s = 1; rw [v]; simp
 have h : x = y := DFunLike.ext _ _ (fun i => by
   have l := DFunLike.congr_fun u i.succ; rw [parametrize_succ, parametrize_succ] at l; apply mul_left_cancel₀ _ l; intro e; apply v; exact Subtype.ext (sub_eq_zero.mp e).symm); rw [h]

def coneSimplex : SingularSimplex X (n+1) :=
  (SimplexCone.isQuotientMap n).lift (coneParam H t) (coneParam_factors H t)

lemma coneSimplex_apply (u x) : coneSimplex H t (parametrize n (u, x)) = H (u, t x) :=
  DFunLike.congr_fun ((SimplexCone.isQuotientMap n).lift_comp (coneParam H t)
      (coneParam_factors H t)) (u, x)

lemma coneSimplex_apex : coneSimplex H t (vertex 0) = w := by
  rw [← SimplexCone.at_one (vertex (0 : Fin (n+1))), coneSimplex_apply]; simp

lemma coneSimplex_facet_zero : (coneSimplex H t).comp (facet 0) = t :=
  ContinuousMap.ext
    fun x => by rw [ContinuousMap.comp_apply, facet_zero_eq_base, coneSimplex_apply]; simp

lemma coneSimplex_facet_succ (c : SingularSimplex X (n+1)) (i : Fin (n+2)) :
    (coneSimplex H c).comp (facet i.succ) = coneSimplex H (c.comp (facet i)) := by
 apply ContinuousMap.ext; intro x; obtain ⟨⟨u, x⟩, rfl⟩ := (SimplexCone.isQuotientMap n).surjective x; rw [ContinuousMap.comp_apply, facet_parametrize, coneSimplex_apply, coneSimplex_apply]; rfl

lemma coneSimplex_facet_one (c : SingularSimplex X 0) :
    (coneSimplex H c).comp (facet 1) = ContinuousMap.const (Simplex 0) w := by
 apply ContinuousMap.ext; intro x; have : Subsingleton (Simplex 0) := inferInstanceAs (Subsingleton (↥(Analysis.FunctionSimplex.stdSimplex ℝ (Fin 1)))); rw [show x = vertex 0 from Subsingleton.elim .., ContinuousMap.comp_apply, facet_vertex]; exact coneSimplex_apex H c

def cone (n) : Chains R X n →ₗ[R] Chains R X (n+1) :=
  linearExtend fun c => generator (coneSimplex H c)

@[simp] lemma cone_generator : cone R H n (generator t) = generator (coneSimplex H t) := by
  simp [cone]

lemma boundary_cone_zero (x : Chains R X 0) :
    boundary R 0 (cone R H 0 x) = x-augment R x • generator (ContinuousMap.const
        (Simplex 0) w) := by
 refine DFunLike.congr_fun (show (boundary R 0).comp (cone R H 0) = LinearMap.id-(LinearMap.toSpanSingleton R _ (generator (R := R) (ContinuousMap.const (Simplex 0) w))).comp (augment R) from hom_ext (fun t => ?_)) x; simp [Fin.sum_univ_two, coneSimplex_facet_one, coneSimplex_facet_zero, sub_eq_add_neg]

lemma boundary_cone_succ (x : Chains R X (n+1)) :
    boundary R _ (cone R H _ x) = x-cone R H _ (boundary R _ x) := by
 refine DFunLike.congr_fun (show (boundary R (n+1)).comp (cone R H (n+1)) = LinearMap.id-(cone R H n).comp (boundary R n) from hom_ext (fun t => ?_)) x; simp only [LinearMap.comp_apply, LinearMap.id_coe, id_eq, LinearMap.sub_apply, cone_generator, boundary_generator]; rw [Fin.sum_univ_succ]; simp [pow_succ, coneSimplex_facet_zero, coneSimplex_facet_succ, map_sum, sub_eq_add_neg]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {s : Set V}

def linearContraction (h : Convex ℝ s) (z : s) : Contraction z where
 toFun p := ⟨(1-(p.1 : ℝ)) • p.2.val + (p.1 : ℝ) • z.val, h p.2.prop z.prop (unitInterval.one_minus_nonneg _) (unitInterval.nonneg _) (by simp)⟩
 continuous_toFun := by fun_prop
 map_zero_left := by intro; ext1; simp
 map_one_left := by intro; ext1; simp

theorem subsingleton_of_contractible [ContractibleSpace X] (n) :
    Subsingleton (Homology R X (n+1)) := by
 obtain ⟨w, ⟨H⟩⟩ := id_nullhomotopic X; rw [Homology, (singularComplex R X).subsingleton_homology_iff]; intro x hx; rw [(singularComplex R X).mem_cycles_succ] at hx; refine ⟨cone R H _ x, ?_⟩; change boundary R _ x = 0 at hx; change boundary R _ _ = x; erw [boundary_cone_succ, hx, map_zero, sub_zero]

end Chains
end

end OAI.Topology.SingularHomology

/-! ## Faces in universal chains -/

namespace OAI.Topology.SingularHomology

open Function Set _root_.Topology
open Chains
noncomputable section
universe u
variable (R : Type*) [CommRing R] {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

lemma push_comp (f : C(X, Y)) (g : C(Y, Z)) (n x) :
    push R g n (push R f n x) = push R (g.comp f) n x :=
  (DFunLike.congr_fun (congrFun (congrArg ChainMap.f (inducedMap_comp R f g)) n) x).symm

lemma push_id (n) (x : Chains R X n) : push R (ContinuousMap.id X) n x = x :=
  DFunLike.congr_fun (congrFun (congrArg ChainMap.f (inducedMap_id R X)) n) x

lemma augment_push (f : C(X, Y)) (x) : Chains.augment R (push R f 0 x) = Chains.augment R x :=
  DFunLike.congr_fun (show (Chains.augment R).comp (push R f 0) = Chains.augment R from hom_ext
      (fun f => by simp)) x

structure CosemisimplicialSpace where
  X : ℕ → Type u
  [topology : ∀ n, TopologicalSpace (X n)]
  coface {n} : Fin (n+2)→ C(X n, X (n+1))
  coface_comp {n : ℕ} (a b : Fin (n+2)) (h : a ≤ b) : (coface a.castSucc).comp (coface b) = (coface b.succ).comp (coface a)
attribute [instance] CosemisimplicialSpace.topology
namespace CosemisimplicialSpace
variable (A : CosemisimplicialSpace) {m n : ℕ}

abbrev chains (n m) := Chains R (A.X n) m

def coboundary (n m : ℕ) : A.chains R n m →ₗ[R] A.chains R (n+1) m :=
  ∑ i, (-1 : R)^i.val • push R (A.coface i) m

lemma coboundary_apply (x : A.chains R n m) :
    A.coboundary R n m x =∑ i, (-1 : R)^i.val • push R (A.coface i) m x := by
  simp [coboundary]

lemma coboundary_sq (x : A.chains R n m) : A.coboundary R (n+1) m (A.coboundary R n m x) = 0 := by
 rw [coboundary_apply, coboundary_apply]; simp_rw [map_sum, map_smul, push_comp]; refine AlternatingSum.sum_eq_zero R (fun i j => _) (fun i j h => ?_); rw [A.coface_comp i j h]

lemma augment_coboundary (x : A.chains R 0 0) : Chains.augment R (A.coboundary R 0 0 x) = 0 := by
  simp [coboundary_apply, augment_push, Fin.sum_univ_two]

lemma boundary_coboundary (x : A.chains R n (m+1)) :
    boundary R m (A.coboundary R n (m+1) x) = A.coboundary R n m (boundary R m x) := by
  simp [coboundary_apply, map_sum, push_boundary]

structure Contractions where
  c (n : ℕ) : A.X n
  h (n : ℕ) : Contraction (c n)

structure CompatibleChains where
  x (n : ℕ) : A.chains R n n
  boundary_eq_coboundary (n : ℕ) : boundary R n (x (n+1)) = A.coboundary R n n (x n)

variable {R A}
namespace Contractions
variable (H : A.Contractions)

variable (x : A.chains R 0 0)

def extendChains : ∀ n, A.chains R n n
| 0=> x
| i+1=> cone R (H.h (i+1)) i (A.coboundary R i i (extendChains i))
def compatibleChains : A.CompatibleChains R where
 x := H.extendChains x
 boundary_eq_coboundary i := by
   induction i with
   | zero => simp only [extendChains,boundary_cone_zero,augment_coboundary,zero_smul,sub_zero]
   | succ i ih=> rw [extendChains,boundary_cone_succ,boundary_coboundary,ih,coboundary_sq,map_zero,sub_zero]

variable (p q : A.CompatibleChains R)

def homotopyChains : ∀ n, A.chains R n (n+1)
| 0=> cone R (H.h 0) 0 (p.x 0-q.x 0)
| i+1=> cone R (H.h (i+1)) (i+1) (p.x (i+1)-q.x (i+1)- A.coboundary R i (i+1) (homotopyChains i))
lemma boundary_homotopyChains_zero (e : Chains.augment R (p.x 0) = Chains.augment R (q.x 0)) :
    boundary R 0 (H.homotopyChains p q 0) = p.x 0-q.x 0 := by
  rw [homotopyChains, boundary_cone_zero, map_sub, e, sub_self, zero_smul, sub_zero]

lemma boundary_homotopyChains_succ (e : Chains.augment R (p.x 0) = Chains.augment R (q.x 0)) (n) :
    boundary R (n+1) (H.homotopyChains p q (n+1)) = p.x (n+1)-q.x (n+1)-A.coboundary R n (n+1)
      (H.homotopyChains p q n) := by
 suffices h : boundary R n (p.x (n+1)-q.x (n+1)- A.coboundary R n (n+1) (H.homotopyChains p q n))=0 by rw [homotopyChains,boundary_cone_succ,h,map_zero,sub_zero]
 induction n with
 | zero=> rw [map_sub,map_sub,p.boundary_eq_coboundary,q.boundary_eq_coboundary,boundary_coboundary,H.boundary_homotopyChains_zero p q e,map_sub,sub_self]
 | succ n ih=>
   rw [map_sub, map_sub, p.boundary_eq_coboundary, q.boundary_eq_coboundary, boundary_coboundary,
       homotopyChains, boundary_cone_succ, ih, map_zero, sub_zero, map_sub, map_sub, coboundary_sq,
       sub_zero, sub_self]

end Contractions
/-- Interpretation of the carrier in maps of cycles. -/
structure Realization (A : CosemisimplicialSpace) (X Y : Type*) [TopologicalSpace X]
    [TopologicalSpace Y] where
  act {n : ℕ} (x : SingularSimplex X n) : C(A.X n, Y)
  act_coface {n : ℕ} (x : SingularSimplex X (n+1)) (i : Fin (n+2)) : (act x).comp (A.coface i) = act (x.comp (facet i))

namespace Realization
variable (U : Realization A X Y)

def evaluate (c : A.chains R n m) : Chains R X n →ₗ[R] Chains R Y m :=
  linearExtend fun t => push R (U.act t) m c

@[simp] lemma evaluate_generator (c : A.chains R n m) (t) :
    U.evaluate c (generator t) = push R (U.act t) m c := by
  simp [evaluate]

lemma push_coboundary (t : SingularSimplex X (n+1)) (c : A.chains R n m) :
    push R (U.act t) m (A.coboundary R n m c) = U.evaluate c (boundary R n (generator t)) := by
  simp [boundary_generator, coboundary_apply, map_sum, push_comp, U.act_coface]

variable (p q : A.CompatibleChains R)

def chainMap : ChainMap (singularComplex R X) (singularComplex R Y) :=
   ⟨fun n => U.evaluate (p.x n), fun n x => DFunLike.congr_fun (show (U.evaluate (p.x n)).comp
         (boundary R n) = (boundary R n).comp (U.evaluate (p.x (n+1))) from hom_ext
         fun t => by rw [LinearMap.comp_apply, LinearMap.comp_apply, evaluate_generator, ← push_boundary, p.boundary_eq_coboundary, U.push_coboundary])
       x⟩

def chainHomotopy (H : A.Contractions) (e : Chains.augment R (p.x 0) = Chains.augment R (q.x 0)) :
    ChainMap.Homotopy (U.chainMap p) (U.chainMap q) where
 h n := U.evaluate (H.homotopyChains p q n)
 comm_zero x := DFunLike.congr_fun (show U.evaluate (p.x 0)-U.evaluate (q.x 0) = (boundary R 0).comp (U.evaluate (H.homotopyChains p q 0)) from hom_ext fun t => by simp [← push_boundary, H.boundary_homotopyChains_zero p q e]) x
 comm_succ n x := DFunLike.congr_fun (show U.evaluate (p.x (n+1))-U.evaluate (q.x (n+1)) = (boundary R (n+1)).comp (U.evaluate (H.homotopyChains p q (n+1))) + (U.evaluate (H.homotopyChains p q n)).comp (boundary R n) from hom_ext fun t => by simp only [LinearMap.sub_apply, evaluate_generator, LinearMap.comp_apply, LinearMap.add_apply, ← push_boundary, H.boundary_homotopyChains_succ p q e, map_sub, U.push_coboundary, sub_add_cancel]) x

end Realization
end CosemisimplicialSpace
end

end OAI.Topology.SingularHomology
