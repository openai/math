import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Convex
import OAI.Topology.SingularHomology.Chains

/-!
Repeated barycentric subdivision makes chains small relative to a two-set open cover. The
subdivision homotopy then gives excision for relative homology.
-/

/-! ## Estimates for affine simplex maps and barycentric coning -/

namespace OAI.Topology.SingularHomology

open Set Function _root_.Topology unitInterval Chains
noncomputable section
namespace AffineSimplex
variable {m n k : ℕ}

abbrev Coordinates (n : ℕ) := Fin (n+1)→ ℝ

def barycenter (n) : Simplex n := Analysis.FunctionSimplex.stdSimplex.barycenter

lemma barycenter_apply (n) i : barycenter n i = (n+1 : ℝ)⁻¹ := by
 change (Analysis.FunctionSimplex.stdSimplex.barycenter : Simplex n).val i = _; rw [Analysis.FunctionSimplex.stdSimplex.barycenter_apply]; simp

def contractToCenter (n) : Contraction (barycenter n) :=
  linearContraction (Analysis.FunctionSimplex.convex_stdSimplex ℝ _) (barycenter n)

abbrev barycentricCone (g : SingularSimplex (Simplex m) n) := coneSimplex (contractToCenter m) g

lemma barycentricCone_apply (g : SingularSimplex (Simplex m) n) s c :
    (barycentricCone g (SimplexCone.parametrize n (s, c))).val = (1-(s : ℝ)) • (g c).val +
      (s : ℝ) • (barycenter m).val := by
  rw [coneSimplex_apply]; rfl

lemma barycentricCone_vertex_zero (g : SingularSimplex (Simplex m) n) :
    barycentricCone g (vertex 0) = barycenter m :=
  coneSimplex_apex ..

lemma barycentricCone_vertex_succ (g : SingularSimplex (Simplex m) n) (i : Fin (n+1)) :
    barycentricCone g (vertex i.succ) = g (vertex i) := by
 rw [← Fin.succAbove_zero_apply i, ← facet_vertex]; exact DFunLike.congr_fun (coneSimplex_facet_zero (contractToCenter m) g) (vertex i)

variable (f : SingularSimplex (Simplex m) n) (g : SingularSimplex (Simplex n) k)

def IsAffine (f : SingularSimplex (Simplex m) n) :=
  ∃ v : Coordinates n →ₗ[ℝ] Coordinates m, ∀ x : Simplex n, (f x).val = v x.val

lemma isAffine_facet (i : Fin (n+2)) : IsAffine (facet i) :=
  ⟨FunOnFinite.linearMap _ _ i.succAbove, fun _ => rfl⟩

lemma isAffine_id (n) : IsAffine (ContinuousMap.id (Simplex n)) := ⟨LinearMap.id, fun _ => rfl⟩

lemma isAffine_comp (a : IsAffine f) (b : IsAffine g) : IsAffine (f.comp g) := by
 obtain ⟨l, a⟩ := a; obtain ⟨u, b⟩ := b; exact ⟨l.comp u, fun x => (a _).trans (congrArg l (b x))⟩

lemma eq_sum_vertices (x : Simplex n) : x.val=∑ i, x i • (vertex i).val := by
 ext i; simp only [Finset.sum_apply,Pi.smul_apply]; erw [Finset.sum_eq_single i]; exact by change x i=x i • (Pi.single i (1:ℝ) : (Fin (n+1)→ℝ)) i; simp
 · intro j _ l; change x j • (Pi.single j (1 : ℝ) : (Fin (n+1)→ℝ)) i = 0; rw [Pi.single_eq_of_ne l.symm, smul_zero]
 simp

lemma affine_eq_sum (a : IsAffine f) (x : Simplex n) : (f x).val=∑ i, x i • (f (vertex i)).val := by
 obtain ⟨l, w⟩ := a; simp_rw [w]; rw [eq_sum_vertices x, map_sum]; simp

lemma isAffine_of_sum (f : SingularSimplex (Simplex m) n) (a : ∀ x : Simplex n, (f x).val=∑ i,
      x i • (f (vertex i)).val) :
    IsAffine f := by
 refine ⟨∑ i : Fin (n+1), (LinearMap.proj i : Coordinates n →ₗ[ℝ] ℝ).smulRight (f (vertex i)).val, fun x => (a x).trans ?_⟩; simp; rfl

lemma isAffine_barycentricCone (h : IsAffine f) : IsAffine (barycentricCone f) := by
 apply isAffine_of_sum; intro x; obtain ⟨⟨s, x⟩, rfl⟩ := (SimplexCone.isQuotientMap n).surjective x; rw [Fin.sum_univ_succ, barycentricCone_apply, barycentricCone_vertex_zero, SimplexCone.parametrize_zero, affine_eq_sum f h]; simp_rw [SimplexCone.parametrize_succ, barycentricCone_vertex_succ, mul_smul]; rw [← Finset.smul_sum]; exact add_comm ..

variable (a : ℝ)

def DiamLE (f : SingularSimplex (Simplex m) n) (a : ℝ) := ∀ x y, dist (f x) (f y) ≤ a

lemma dist_le_of_vertices (w : Simplex m) (u : IsAffine f) (b : ∀ i, dist (f (vertex i)) w ≤ a)
    (x : Simplex n) :
    dist (f x) w ≤ a := by
 change (f x).val ∈ Metric.closedBall w.val a; rw [affine_eq_sum f u]; exact (convex_closedBall ..).sum_mem (fun i _ => Analysis.FunctionSimplex.stdSimplex.zero_le x i) (Analysis.FunctionSimplex.stdSimplex.sum_eq_one x) (fun i _ => b i)

lemma diamLE_of_vertices (u : IsAffine f) (b : ∀ i j, dist (f (vertex i)) (f (vertex j)) ≤ a) :
    DiamLE f a := by
 intro x y; apply dist_le_of_vertices f a (f y)
 exact u
 intro i; rw [dist_comm]; exact dist_le_of_vertices f a (f (vertex i)) u (fun j => b j i) y

def shrinkFactor (n : ℕ) : ℝ := (n : ℝ)/(n+1)

lemma shrinkFactor_bounds (n) : 0 ≤ shrinkFactor n ∧ shrinkFactor n < 1 :=
  ⟨by unfold shrinkFactor; positivity, by unfold shrinkFactor; rw [div_lt_iff₀ (by positivity)]; linarith⟩

lemma shrinkFactor_le_succ (n) : shrinkFactor n ≤ shrinkFactor (n+1) := by
  unfold shrinkFactor; rw [div_le_div_iff₀ (by positivity) (by positivity)]; push_cast; linarith

lemma dist_barycenter_vertex (u : IsAffine f) (z : DiamLE f a) (j : Fin (n+1)) :
    dist (f (barycenter n)) (f (vertex j)) ≤ shrinkFactor n*a := by
 let w := barycenter n; let P (i : Fin (n+1)) := (f (vertex i)).val
 change ‖(f w).val-P j‖ ≤ shrinkFactor n*a
 rw [affine_eq_sum f u]
 have h : ∑ i, w i • (P i-P j) = (∑ i, w i • P i)-P j := by simp_rw [smul_sub]; rw [Finset.sum_sub_distrib,← Finset.sum_smul,Analysis.FunctionSimplex.stdSimplex.sum_eq_one,one_smul]
 rw [← h]
 refine (norm_sum_le ..).trans ?_; rw [Fin.sum_univ_succAbove _ j]; simp only [sub_self, smul_zero, norm_zero, zero_add]; refine (Finset.sum_le_sum (g := fun i : Fin n => (n+1 : ℝ)⁻¹ * a) ?_).trans ?_
 · intro i _; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Analysis.FunctionSimplex.stdSimplex.zero_le _ _), show w = (barycenter n) from rfl, barycenter_apply]; apply mul_le_mul_of_nonneg_left _ (by positivity); exact z (vertex (j.succAbove i)) (vertex j)
 simp [shrinkFactor, div_eq_mul_inv, mul_assoc]

lemma dist_barycenter_le (u : IsAffine f) (z : DiamLE f a) (x) :
    dist (f x) (f (barycenter n)) ≤ shrinkFactor n*a :=
  dist_le_of_vertices f _ _ u (fun i => by rw [dist_comm]; exact dist_barycenter_vertex f a u z i) x

lemma diamLE_barycentricCone (t : SingularSimplex (Simplex (n+1)) n)
    (f : SingularSimplex (Simplex m) (n+1)) (h : IsAffine f) (z : DiamLE f a) (b : IsAffine t)
    (e : DiamLE (f.comp t) (shrinkFactor n*a)) : DiamLE (f.comp (barycentricCone t))
      (shrinkFactor (n+1)*a) := by
 have w : 0 ≤ a := le_trans dist_nonneg (z (vertex 0) (vertex 0)); apply diamLE_of_vertices _ _ (isAffine_comp _ _ h (isAffine_barycentricCone t b)); intro i j; cases i using Fin.cases with
 | zero=> cases j using Fin.cases with
           | zero=> rw [dist_self]; exact mul_nonneg (shrinkFactor_bounds _).1 w
           | succ j=> simp only [ContinuousMap.comp_apply,barycentricCone_vertex_zero,barycentricCone_vertex_succ]
                      rw [dist_comm]; exact dist_barycenter_le _ _ h z _
 | succ i=>
   cases j using Fin.cases with
   | zero=> simp only [ContinuousMap.comp_apply,barycentricCone_vertex_succ,barycentricCone_vertex_zero]; exact dist_barycenter_le _ _ h z _
   | succ j=> simp only [ContinuousMap.comp_apply,barycentricCone_vertex_succ]; exact (e (vertex i) (vertex j)).trans (mul_le_mul_of_nonneg_right (shrinkFactor_le_succ _) w)

end AffineSimplex
end

end OAI.Topology.SingularHomology

/-! ## The subdivision chain map -/

namespace OAI.Topology.SingularHomology.BarycentricSubdivision

open Set Function _root_.Topology Filter unitInterval Chains AffineSimplex
noncomputable section
variable (R : Type*) [CommRing R] {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n m : ℕ}

def simplexSpace : CosemisimplicialSpace.{0} :=
 { X := Simplex
   coface := facet
   coface_comp := fun _ _ t => facet_facet t }

def contractions : simplexSpace.Contractions := ⟨barycenter, contractToCenter⟩

def realization : simplexSpace.Realization X X := ⟨fun {_} t => t, fun _ _ => rfl⟩

def identityChains : simplexSpace.CompatibleChains R where
 x n := generator (ContinuousMap.id (Simplex n))
 boundary_eq_coboundary n := by
   change boundary R n (generator _) = simplexSpace.coboundary R n n (generator _); erw [boundary_generator, simplexSpace.coboundary_apply R]; apply Finset.sum_congr rfl; intro i w; exact congrArg (fun c : Chains R (Simplex (n+1)) n => (-1 : R)^i.val • c) (push_generator R (facet i) (ContinuousMap.id (Simplex n))).symm

def subdividedChains : simplexSpace.CompatibleChains R :=
  contractions.compatibleChains ((identityChains R).x 0)

def subdividedSimplex (n) : Chains R (Simplex n) n := (subdividedChains R).x n

lemma subdividedSimplex_zero :
    subdividedSimplex R 0 = generator (ContinuousMap.id (Simplex 0)) := rfl

lemma subdividedSimplex_succ (n) :
    subdividedSimplex R (n+1) = cone R (contractToCenter (n+1)) n (∑ i,
        (-1 : R)^i.val • push R (facet i) n (subdividedSimplex R n)) := by
 have h : (subdividedChains R).x (n+1)=cone R (contractions.h (n+1)) n (simplexSpace.coboundary R n n ((subdividedChains R).x n)) := by rw [show (subdividedChains R).x= contractions.extendChains ((identityChains R).x 0) from rfl,CosemisimplicialSpace.Contractions.extendChains]
 rw [simplexSpace.coboundary_apply R] at h; exact h

def chainMap : ChainMap (singularComplex R X) (singularComplex R X) :=
  realization.chainMap (subdividedChains R)

abbrev subdivide (n) : Chains R X n →ₗ[R] Chains R X n := (chainMap R).f n

lemma subdivide_generator (f : SingularSimplex X n) :
    subdivide R n (generator f) = push R f n (subdividedSimplex R n) :=
  realization.evaluate_generator ((subdividedChains R).x n) f

lemma identityChains_map :
    (realization (X := X)).chainMap (identityChains R) = ChainMap.id (singularComplex R X) := by
  apply ChainMap.ext; funext n; apply hom_ext; intro t; change (realization (X := X)).evaluate _ (generator t) = generator t; rw [CosemisimplicialSpace.Realization.evaluate_generator]; change push _ _ _ (generator _) = generator t; erw [push_generator]; rfl

lemma augment_eq :
    Chains.augment R ((identityChains R).x 0) = Chains.augment R ((subdividedChains R).x 0) := rfl

def chainHomotopy :=
  (realization (X := X)).chainHomotopy (identityChains R) (subdividedChains R) contractions
    (augment_eq R)

abbrev homotopyOp (n) : Chains R X n→ₗ[R] Chains R X (n+1) := (chainHomotopy R).h n

lemma homotopy_zero (x : Chains R X 0) : x-subdivide R 0 x = boundary R 0 (homotopyOp R 0 x) := by
  have h := (chainHomotopy R).comm_zero x; rw [show ((realization (X := X)).chainMap (identityChains R)).f 0 = (ChainMap.id (singularComplex R X)).f 0 from congrArg (fun z => z.f 0) (identityChains_map (X := X) R)] at h; exact h

lemma homotopy_succ (x : Chains R X (n+1)) :
    x-subdivide R (n+1) x = boundary R _ (homotopyOp R _ x) + homotopyOp R n (boundary R n x) := by
  have h := (chainHomotopy R).comm_succ n x; rw [show ((realization (X := X)).chainMap (identityChains R)).f (n+1) = (ChainMap.id (singularComplex R X)).f (n+1) from congrArg (fun z => z.f (n+1)) (identityChains_map (X := X) R)] at h; exact h

lemma evaluate_supported (x : simplexSpace.chains R n m) (U : Set X) :
    supportedIn R U n ≤ (supportedIn R U m).comap (realization.evaluate x) := by
 apply supported_le; intro f h; change realization.evaluate x (generator f) ∈ supportedIn R U m; rw [CosemisimplicialSpace.Realization.evaluate_generator]; exact push_supportedIn R (realization.act f) (fun u _ => h u) m (mem_supportedIn_univ x)

lemma subdivide_supported (U : Set X) (n) :
    supportedIn R U n ≤ (supportedIn R U n).comap (subdivide R n) :=
  evaluate_supported R _ _

lemma homotopyOp_supported (U : Set X) (n) :
    supportedIn R U n ≤ (supportedIn R U (n+1)).comap (homotopyOp R n) :=
  evaluate_supported R _ _

lemma subdivide_push (f : C(X, Y)) (x : Chains R X n) :
    subdivide R n (push R f n x) = push R f n (subdivide R n x) :=
  DFunLike.congr_fun (show (subdivide R n).comp (push R f n) = (push R f n).comp
      (subdivide R n) from hom_ext fun t => by simp [subdivide_generator, push_comp]) x

private def meshBound (f : SingularSimplex (Simplex m) n) (k : ℕ) (a : ℝ) : Submodule R (Chains R (Simplex n) k) := supported R { t | IsAffine t ∧ DiamLE (f.comp t) (shrinkFactor k*a) }

lemma subdividedSimplex_mem_meshBound (f : SingularSimplex (Simplex m) n) (a : ℝ) (h : IsAffine f)
    (z : DiamLE f a) :
    subdividedSimplex R n ∈ meshBound R f n a := by
 induction n with
 | zero=>
   rw [subdividedSimplex_zero]; apply generator_mem_supported; refine ⟨isAffine_id _, fun x y => ?_⟩; rw [@Subsingleton.elim _ (inferInstanceAs (Subsingleton ↥(Analysis.FunctionSimplex.stdSimplex ℝ (Fin 1)))) x y, dist_self]; simp [shrinkFactor]
 | succ n ih =>
   rw [subdividedSimplex_succ, map_sum]; apply Submodule.sum_mem; intro i _; rw [map_smul]; apply Submodule.smul_mem
   refine supported_le (M := (meshBound R f (n+1) a).comap ((cone R (contractToCenter (n+1)) n).comp
         (push R (facet i) n))) ?_ (ih (f.comp (facet i)) (isAffine_comp _ _ h (isAffine_facet i))
       (fun u v => z _ _))
   rintro t ⟨u, w⟩; change cone R _ _ (push R (facet i) _ (generator t)) ∈ meshBound R f (n+1) a; rw [push_generator, cone_generator]; have H := isAffine_comp _ _ (isAffine_facet i) u; exact generator_mem_supported ⟨isAffine_barycentricCone _ H, diamLE_barycentricCone a ((facet i).comp t) f h z H w⟩

def affineChains (n m : ℕ) (a : ℝ) := supported R {f : SingularSimplex (Simplex n) m | IsAffine f ∧ DiamLE f a}

lemma mesh_shrinks (a : ℝ) :
    affineChains R n m a ≤ (affineChains R n m (shrinkFactor m*a)).comap (subdivide R m) := by
 apply supported_le; rintro f ⟨h, z⟩; change subdivide R _ (generator f) ∈ affineChains R n m (shrinkFactor m*a); rw [subdivide_generator]; refine supported_le (M := (affineChains R _ _ _).comap (push R f m)) ?_ (subdividedSimplex_mem_meshBound R f a h z); rintro t ⟨u, b⟩; change push R f m (generator t) ∈ affineChains R n m (shrinkFactor m*a); rw [push_generator]; exact generator_mem_supported ⟨isAffine_comp _ _ h u, b⟩

def iterate (k n : ℕ) : Chains R X n →ₗ[R] Chains R X n := subdivide R n ^ k

lemma iterate_zero (x : Chains R X n) : iterate R 0 n x = x := rfl

lemma iterate_succ (k : ℕ) (x : Chains R X n) :
    iterate R (k+1) n x = subdivide R n (iterate R k n x) := by
  unfold iterate; rw [pow_succ']; rfl

lemma iterate_push (k) (f : C(X, Y)) (x : Chains R X n) :
    iterate R k n (push R f n x) = push R f n (iterate R k n x) := by
 induction k with
 | zero=> rfl
 | succ k ih=> rw [BarycentricSubdivision.iterate_succ,iterate_succ,ih,subdivide_push]

lemma iterate_mesh_bound (k) :
    iterate R k n (generator (ContinuousMap.id (Simplex n))) ∈ affineChains R n n
      (shrinkFactor n^k) := by
 induction k with
 | zero=> rw [BarycentricSubdivision.iterate_zero]; apply generator_mem_supported; refine ⟨isAffine_id _,fun x y=>?_⟩; rw [pow_zero]; exact (Metric.dist_le_diam_of_mem (Analysis.FunctionSimplex.bounded_stdSimplex _) x.prop y.prop).trans Analysis.FunctionSimplex.diam_stdSimplex_le
 | succ k ih=> rw [BarycentricSubdivision.iterate_succ,pow_succ']; exact mesh_shrinks R _ ih

end

end OAI.Topology.SingularHomology.BarycentricSubdivision

/-! ## Excision for two open sets -/

namespace OAI.Topology.SingularHomology

open Function Set _root_.Topology Filter Chains
noncomputable section
variable (R : Type*) [CommRing R] {X : Type*} [TopologicalSpace X] {n m : ℕ}
namespace Excision
open BarycentricSubdivision
open AffineSimplex
variable (U V : Set X)

def smallComplex : Subcomplex (singularComplex R X) := supportedComplex R U ⊔ supportedComplex R V

abbrev smallChains (n) : Submodule R (Chains R X n) := (smallComplex R U V).chains n

abbrev unionChains (n) := supportedIn R (U∪V) n

lemma smallComplex_le : smallComplex R U V ≤ supportedComplex R (U∪V) :=
  sup_le (supportedComplex_mono subset_union_left) (supportedComplex_mono subset_union_right)

lemma smallChains_eq_sup (n) : smallChains R U V n = supportedIn R U n⊔supportedIn R V n := rfl

lemma smallChains_eq_supported (n) :
    smallChains R U V n = supported R (simplicesIn U n ∪ simplicesIn V n) :=
  supported_union.symm

lemma preserves_smallChains (x : Chains R X n) (h : x ∈ smallChains R U V n)
    (f : Chains R X n→ₗ[R] Chains R X m)
     (l : supportedIn R U n ≤ (supportedIn R U m).comap f) (r : supportedIn R V n ≤
         (supportedIn R V m).comap f) : f x ∈ smallChains R U V m := by
 rw [smallChains_eq_sup] at h ⊢; obtain ⟨y, a, z, b, rfl⟩ := Submodule.mem_sup.mp h; exact Submodule.mem_sup.mpr ⟨f y, l a, f z, r b, (map_add ..).symm⟩

private def eventuallySmall (n) : Submodule R (Chains R X n) where
 carrier := {x| ∀ᶠ k in atTop, iterate R k n x∈smallChains R U V n}
 zero_mem' := by simp
 add_mem' {_ _} a b := by filter_upwards [a,b] with k u v; rw [map_add]; exact Submodule.add_mem _ u v
 smul_mem' c _ a:= by filter_upwards [a] with k u; rw [map_smul]; exact Submodule.smul_mem _ _ u

variable {U V}

lemma eventually_mem_smallChains (p : IsOpen U) (q : IsOpen V) (x) (h : x ∈ unionChains R U V n) :
    ∀ᶠ k in atTop, iterate R k n x ∈ smallChains R U V n := by
 refine supported_le (M := eventuallySmall R U V n) ?_ h; intro t w
 let u (i : Bool) := t ⁻¹' cond i U V
 obtain ⟨δ, d, a⟩ := lebesgue_number_lemma_of_metric (c := u) isCompact_univ (fun i => by cases i; exact q.preimage t.continuous; exact p.preimage t.continuous) (fun z _ => by
    rcases w z with h|h; exact mem_iUnion.mpr ⟨true,h⟩; exact mem_iUnion.mpr ⟨false,h⟩)
 change ∀ᶠ k in atTop, _ ∈ _
 filter_upwards [((tendsto_pow_atTop_nhds_zero_of_lt_one (shrinkFactor_bounds n).1
         (shrinkFactor_bounds n).2).eventually (gt_mem_nhds d))] with k (h : shrinkFactor n ^ k < δ)
 rw [smallChains_eq_supported, show iterate R k n (generator t) = push R t n
     (iterate R k n (generator (ContinuousMap.id
         (Simplex n)))) from by rw [← iterate_push, push_generator, ContinuousMap.comp_id]]
 refine supported_le (M := (supported R _).comap (push R t n)) ?_ (iterate_mesh_bound R k); rintro f ⟨_, v⟩; obtain ⟨i, b⟩ := a (f (vertex 0)) (mem_univ _); change push R t n (generator f) ∈ supported R _; rw [push_generator]; apply generator_mem_supported; cases i; exact Or.inr (fun s => b ((v s (vertex 0)).trans_lt h)); exact Or.inl (fun s => b ((v s (vertex 0)).trans_lt h))

variable {R}

lemma iterate_mem_unionChains (k) (x) (h : x ∈ unionChains R U V n) :
    iterate R k n x ∈ unionChains R U V n := by
 induction k with
 | zero=> exact h
 | succ k ih=> rw [BarycentricSubdivision.iterate_succ]; exact subdivide_supported R (U∪V) n ih

lemma iterate_relative_cycle (k) (x : Chains R X n) (h : (smallComplex R U V).projection.f n x ∈
      (smallComplex R U V).quotientComplex.cycles n) :
    (smallComplex R U V).projection.f n (iterate R k n x) ∈
      (smallComplex R U V).quotientComplex.cycles n := by
 induction k with
 | zero=> exact h
 | succ k ih=> cases n with
    | zero=> simp
    | succ n=> erw [Subcomplex.projection_mem_cycles] at ih ⊢; change boundary R n _ ∈ smallChains R _ _ n; rw [BarycentricSubdivision.iterate_succ,show boundary R n (subdivide R (n+1) _)=subdivide R n (boundary R n (iterate R k (n+1) x)) from ((chainMap R).comm n _).symm]; exact preserves_smallChains R U V _ ih _ (subdivide_supported R U n) (subdivide_supported R V n)

private lemma subdivision_homologous (x : Chains R X n) (h : (smallComplex R U V).projection.f n x ∈
      (smallComplex R U V).quotientComplex.cycles n) :
    x-subdivide R n x-boundary R n (homotopyOp R n x) ∈ smallChains R U V n := by
 cases n with
 | zero=> rw [homotopy_zero,sub_self]; exact Submodule.zero_mem _
 | succ n=> rw [homotopy_succ,add_sub_cancel_left]; exact preserves_smallChains R U V _ ((Subcomplex.projection_mem_cycles _).1 h) _ (homotopyOp_supported R U n) (homotopyOp_supported R V n)

private lemma iterate_homologous (k : ℕ) (x) (t : x ∈ unionChains R U V n)
    (h : (smallComplex R U V).projection.f n x ∈ (smallComplex R U V).quotientComplex.cycles n) :
    ∃ y ∈ unionChains R U V (n+1), x-iterate R k n x-boundary R n y ∈ smallChains R U V n := by
 induction k with
 | zero=> refine ⟨0, Submodule.zero_mem _,by rw [BarycentricSubdivision.iterate_zero,sub_self,map_zero,sub_zero]; exact Submodule.zero_mem _⟩
 | succ k ih=>
   obtain ⟨y, v, w⟩ := ih; have a := subdivision_homologous _ (iterate_relative_cycle k x h); refine ⟨y+homotopyOp R n (iterate R k n x), Submodule.add_mem _ v (homotopyOp_supported R _ n (iterate_mem_unionChains k x t)), ?_⟩; rw [BarycentricSubdivision.iterate_succ, map_add]; refine (Eq.mp ?_ (Submodule.add_mem _ w a)); congr 1; abel

theorem exists_small_representative (p : IsOpen U) (q : IsOpen V) (x) (t : x ∈ unionChains R U V n)
    (h : (smallComplex R U V).projection.f n x ∈ (smallComplex R U V).quotientComplex.cycles n) :
    ∃ y ∈ unionChains R U V (n+1), x-boundary R n y ∈ smallChains R U V n := by
 obtain ⟨k, a⟩ := (eventually_mem_smallChains R p q x t).exists; obtain ⟨y, v, w⟩ := iterate_homologous k x t h; refine ⟨y, v, Eq.mp ?_ (Submodule.add_mem _ w a)⟩; congr 1; abel

end Excision

namespace Subcomplex
variable {R} {A : Complex R}

lemma mem_cycles_iff (B : Subcomplex A) (x) :
    x ∈ B.complex.cycles n ↔ B.inclusion.f n x ∈ A.cycles n :=
  ⟨B.inclusion.maps_cycles, B.shortExact.reflects_cycles⟩

lemma quasiIso_inclusion {B C : Subcomplex A} (k : B ≤ C)
    (q : ∀ n x, x ∈ C.chains n→ B.projection.f n x ∈ B.quotientComplex.cycles n → ∃ y ∈
        C.chains (n+1), x-A.d n y ∈ B.chains n) : (inclusionOfLE k).QuasiIso := by
 intro n; constructor
 · apply ((inclusionOfLE k).injective_iff n).2; rintro ⟨x, a⟩ _ ⟨⟨y, t⟩, w⟩; replace w : A.d n y = x := congrArg Subtype.val w
   obtain ⟨z, l, h⟩ := q (n+1) y t ((B.projection_mem_cycles).2 (w.symm ▸ a)); refine ⟨⟨_, h⟩, Subtype.ext ?_⟩; change A.d n (_-_) = _; rw [map_sub, A.d_sq, sub_zero, w]
 apply ((inclusionOfLE k).surjective_iff n).2; rintro ⟨x, a⟩ t; obtain ⟨y, h, l⟩ := q n x a (B.projection.maps_cycles ((C.mem_cycles_iff _).1 t)); refine ⟨⟨_, l⟩, (B.mem_cycles_iff _).2 (Submodule.sub_mem _ ((C.mem_cycles_iff _).1 t) (A.d_mem_cycles n y)), ⟨-(⟨y, h⟩ : (C.chains (n+1))), Subtype.ext ?_⟩⟩; change A.d n (-y) = x-A.d n y-x; rw [map_neg]; abel

end Subcomplex

namespace Excision
variable {U V : Set X}

theorem quasiIso_smallComplex (p : IsOpen U) (q : IsOpen V) :
    (Subcomplex.inclusionOfLE (smallComplex_le R U V)).QuasiIso :=
  Subcomplex.quasiIso_inclusion _ (fun _ x => exists_small_representative p q x)

theorem quasiIso_of_cover (p : IsOpen U) (q : IsOpen V) (a : U∪V = univ) :
    (smallComplex R U V).inclusion.QuasiIso := by
 let Z := supportedComplex R (U∪V); have h : Z.inclusion.QuasiIso := Z.inclusion.quasiIso_of_bijective (fun n => ⟨Z.shortExact.injective n, fun x => ⟨⟨x, by change x ∈ (supportedComplex R (U∪V)).chains n; rw [a]; exact mem_supportedIn_univ x⟩, rfl⟩⟩); rw [show (smallComplex R U V).inclusion = Z.inclusion.comp (Subcomplex.inclusionOfLE (smallComplex_le R U V)) from rfl]; exact ChainMap.quasiIso_comp _ _ (quasiIso_smallComplex R p q) h

end Excision
end

end OAI.Topology.SingularHomology

namespace OAI.Topology.SingularHomology

open Function Set _root_.Topology
noncomputable section
variable {R : Type*} [CommRing R]
namespace DirectSum
variable (A B : Complex R)

def complex : Complex R where
 M n := A.M n × B.M n
 d n := (A.d n).prodMap (B.d n)
 d_sq n _ := Prod.ext (A.d_sq n _) (B.d_sq n _)

lemma mem_cycles (n) (x : (complex A B).M n) :
    x ∈ (complex A B).cycles n ↔ x.1 ∈ A.cycles n ∧ x.2 ∈ B.cycles n := by
  cases n with
| zero=> simp
| succ n=> rw [Complex.mem_cycles_succ,Complex.mem_cycles_succ,Complex.mem_cycles_succ]; exact Prod.mk_inj
def fst : ChainMap (complex A B) A := ⟨fun n => LinearMap.fst R (A.M n) (B.M n), fun _ _ => rfl⟩

def snd : ChainMap (complex A B) B := ⟨fun n => LinearMap.snd R (A.M n) (B.M n), fun _ _ => rfl⟩

def homologyEquiv (n) : (complex A B).Homology n ≃ₗ[R] A.Homology n × B.Homology n :=
  LinearEquiv.ofBijective (((fst A B).homologyMap n).prod ((snd A B).homologyMap n)) (by
 constructor
 · apply LinearMap.ker_eq_bot.mp; apply eq_bot_iff.mpr; intro x v; obtain ⟨x, h, rfl⟩ := (complex A B).exists_representative n x; rw [LinearMap.mem_ker] at v
   obtain ⟨y, e⟩ := (A.cycleClass_eq_zero_iff _).1 (show A.cycleClass _ ((fst A B).maps_cycles h) = 0 from congrArg Prod.fst v); obtain ⟨w, t⟩ := (B.cycleClass_eq_zero_iff _).1 (show B.cycleClass _ ((snd A B).maps_cycles h) = 0 from congrArg Prod.snd v); rw [Submodule.mem_bot, Complex.cycleClass_eq_zero_iff]; exact ⟨(y, w), Prod.ext e t⟩
 rintro ⟨x, y⟩; obtain ⟨c, k, rfl⟩ := A.exists_representative n x; obtain ⟨d, l, rfl⟩ := B.exists_representative n y; exact ⟨(complex A B).cycleClass _ ((mem_cycles A B n (c, d)).2 ⟨k, l⟩), rfl⟩)

end DirectSum

namespace Subcomplex
variable {D : Complex R} (A B : Subcomplex D)

private abbrev interLeft : ChainMap (A⊓B).complex A.complex := inclusionOfLE inf_le_left

private abbrev interRight : ChainMap (A⊓B).complex B.complex := inclusionOfLE inf_le_right

private abbrev leftToSum : ChainMap A.complex (A⊔B).complex := inclusionOfLE le_sup_left

private abbrev rightToSum : ChainMap B.complex (A⊔B).complex := inclusionOfLE le_sup_right

def signedDiagonal : ChainMap (A⊓B).complex (DirectSum.complex A.complex B.complex) :=
  ⟨fun n => ((interLeft A B).f n).prod (- (interRight A B).f n), fun n x => Prod.ext
      ((interLeft A B).comm n x) (by
   change -((interRight A B).f n _) = B.complex.d n (-((interRight A B).f (n+1) x)); rw [(interRight A B).comm, map_neg])⟩

def sumMap : ChainMap (DirectSum.complex A.complex B.complex) (A⊔B).complex :=
  ⟨fun n => ((leftToSum A B).f n).coprod ((rightToSum A B).f n), fun n x => by
 change ((leftToSum A B).f n (A.complex.d n x.1))+((rightToSum A B).f n (B.complex.d n x.2)) = _; rw [(leftToSum A B).comm, (rightToSum A B).comm]; exact (map_add ..).symm⟩

lemma shortExact_sum : ShortExact (signedDiagonal A B) (sumMap A B) := by
 constructor
 · intro n x y h; exact Subtype.ext (congrArg (fun p : (DirectSum.complex A.complex B.complex).M n => p.1.val) h)
 · rintro n ⟨x, w⟩; obtain ⟨y, u, z, v, rfl⟩ := Submodule.mem_sup.mp w; exact ⟨(⟨y, u⟩, ⟨z, v⟩), rfl⟩
 intro n x; constructor
 · rintro p; have w : x.1.val+x.2.val = 0 := congrArg Subtype.val p
   have t : x.1.val = -x.2.val := eq_neg_of_add_eq_zero_left w
   refine ⟨(⟨x.1.val, x.1.prop, t.symm ▸ (B.chains n).neg_mem x.2.prop⟩ : (A⊓B).complex.M n), Prod.ext rfl (Subtype.ext ?_)⟩; change -x.1.val = _; rw [t, neg_neg]
 rintro ⟨c, rfl⟩; exact Subtype.ext (add_neg_cancel c.val)

end Subcomplex

variable (R) {X : Type*} [TopologicalSpace X]
open Chains
namespace Excision
variable (U V : Set X)

variable {U V} (h : Disjoint U V)

include h in
theorem bijective_sum_of_disjoint (n : ℕ) :
    Bijective ((Subcomplex.sumMap (supportedComplex R U) (supportedComplex R V)).f n) := by
 constructor
 · apply LinearMap.ker_eq_bot.mp; apply eq_bot_iff.mpr; intro x v; obtain ⟨⟨y, t⟩, k⟩ := ((Subcomplex.shortExact_sum _ _).exactAt n x).mp v; rw [← k]
   suffices y=0 by subst y; rw [Submodule.mem_bot]; exact map_zero _
   change Chains R X n at y; apply (@Submodule.mem_bot R _ _ _ _ y).1
   have i : supportedIn R (U∩V) n=⊥:= by
     change supported R _=⊥; rw [show U∩V=∅ from disjoint_iff_inter_eq_empty.mp h, show simplicesIn (∅:Set X) n=∅ from eq_empty_of_forall_notMem (fun f w => w (vertex 0)), supported, Finsupp.supported_empty]
   rw [← i]; exact (show y ∈ (supportedComplex R (U∩V)).chains n from by rw [supportedComplex_inter]; exact t)
 exact (Subcomplex.shortExact_sum ..).surjective n

variable (p : IsOpen U) (q : IsOpen V) (c : U∪V = univ)

open DirectSum

abbrev subspaceEquiv (n) := (subspaceMap R U).homologyEquiv (quasiIso_subspaceMap R U) n

def coverEquiv (n) : (smallComplex R U V).complex.Homology n ≃ₗ[R] Homology R X n :=
  (smallComplex R U V).inclusion.homologyEquiv (quasiIso_of_cover R p q c) n

def disjointUnionEquiv (n) : (Homology R (↥U) n × Homology R (↥V) n) ≃ₗ[R] Homology R X n :=
   ((LinearEquiv.prodCongr (subspaceEquiv R (U := U) n) (subspaceEquiv R (U := V) n)).trans
       ((homologyEquiv (supportedComplex R U).complex (supportedComplex R V).complex n).symm)).trans
     (((Subcomplex.sumMap _ _).homologyEquiv (ChainMap.quasiIso_of_bijective _
           (bijective_sum_of_disjoint R h)) n).trans (coverEquiv R p q c n))

end Excision

end

end OAI.Topology.SingularHomology

/-! ## Relative homology and open embeddings -/

namespace OAI.Topology.SingularHomology

open Set Function _root_.Topology Chains
noncomputable section
variable (R : Type*) [CommRing R] {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]
namespace Relative
variable (U : Set X) (V : Set Y) (f : C(X, Y))

abbrev complex := (supportedComplex R U).quotientComplex

def inducedMap (h : MapsTo f U V) : ChainMap (Relative.complex R U) (Relative.complex R V) :=
  Subcomplex.quotientMap (A := supportedComplex R U) (F := supportedComplex R V)
    (f := SingularHomology.inducedMap R f) (push_supportedIn R f h)

lemma inducedMap_id {U V : Set X} (k : U ⊆ V) :
    Relative.inducedMap R U V (ContinuousMap.id X) k = Subcomplex.quotientMapOfLE
      (supportedComplex_mono k) := by
 apply ChainMap.ext; funext n; apply LinearMap.ext; intro x; obtain ⟨x, rfl⟩ := (supportedComplex R U).shortExact.surjective n x; exact congrArg ((supportedComplex R V).projection.f n) (push_id R n x)

open Excision
variable {n : ℕ}

lemma mem_smallChains_iff (i : IsEmbedding f) (x : Chains R Y n) :
    x ∈ smallChains R (range f) V n ↔ ∃ y, x-push R f n y ∈ supportedIn R V n := by
 rw [smallChains_eq_sup, Submodule.mem_sup, ← Set.image_univ, ← Chains.map_supportedIn R f i.isInducing]; constructor
 · rintro ⟨y, ⟨z, u, rfl⟩, w, t, rfl⟩; refine ⟨z, ?_⟩; rwa [add_sub_cancel_left]
 rintro ⟨y, h⟩; exact ⟨_, ⟨y, mem_supportedIn_univ y, rfl⟩, _, h, by rw [add_sub_cancel]⟩

private lemma mem_unionChains (_p : IsOpen V) (_i : IsOpenEmbedding f) (k : range f∪ V = Set.univ)
    (x : Chains R Y n) :
    x ∈ unionChains R (range f) V n := by
  rw [unionChains, k]; exact mem_supportedIn_univ x

lemma exists_preimage_mod_boundaries (p : IsOpen V) (i : IsOpenEmbedding f)
    (k : range f∪ V = Set.univ) (x : Chains R Y n)
   (h : (smallComplex R (range f) V).projection.f n x ∈
       (smallComplex R (range f) V).quotientComplex.cycles n) :
     ∃ u t, x-boundary R n u-push R f n t ∈ supportedIn R V n := by
 obtain ⟨u, _, v⟩ := Excision.exists_small_representative i.isOpen_range p x (mem_unionChains R V f p i k x) h; obtain ⟨w, h⟩ := (mem_smallChains_iff R V f i.isEmbedding _).1 v; exact ⟨u, w, h⟩

variable {V}

theorem excision (p : IsOpen V) (i : IsOpenEmbedding f) (k : range f∪ V = Set.univ) :
    (Relative.inducedMap R (f ⁻¹' V) V f (fun _ h => h)).QuasiIso := by
 intro n; let B := supportedComplex R V; let A := supportedComplex R (f ⁻¹' V); constructor
 · apply (ChainMap.injective_iff _ _).mpr; intro x hx b; obtain ⟨x, rfl⟩ := A.shortExact.surjective n x; change B.projection.f _ (push R f n x) ∈ B.quotientComplex.boundaries n at b; obtain ⟨u, q⟩ := B.projection_mem_boundaries.mp b; change Chains R Y (n+1) at u; change Chains R X n at x; let d := smallComplex R (range f) V; have h : d.projection.f (n+1) u ∈ d.quotientComplex.cycles (n+1) := d.projection_mem_cycles.mpr ((mem_smallChains_iff R V f i.isEmbedding (boundary R n u)).mpr ⟨x, (supportedIn R V n).neg_mem_iff.mp (by rw [neg_sub]; exact q)⟩)
   obtain ⟨y, t, v⟩ := exists_preimage_mod_boundaries R V f p i k u h; apply A.projection_mem_boundaries.mpr; refine ⟨t, supportedIn_preimage R f i.isEmbedding _ ?_⟩; have l : boundary R n (u-boundary R (n+1) y-push R f (n+1) t) ∈ supportedIn R V n := B.d_mem v
   rw [map_sub, map_sub, show boundary R n (boundary R (n+1) y) =
       0 from (singularComplex R Y).d_sq n y] at l
   change push R f n (x-boundary R n t) ∈ _; rw [map_sub, push_boundary]; change (push R f n x-boundary R n u) ∈ _ at q; exact Eq.mp (by congr 1; abel) (Submodule.add_mem _ q l)
 apply (ChainMap.surjective_iff _ n).mpr; intro y t; obtain ⟨x, rfl⟩ := B.shortExact.surjective _ y; change Chains R Y n at x; let C := smallComplex R (range f) V; have le_c : B ≤ C := le_sup_right; have v : C.projection.f n x ∈ C.quotientComplex.cycles n := by
   exact (Subcomplex.quotientMapOfLE le_c).maps_cycles t
 obtain ⟨u, z, e⟩ := exists_preimage_mod_boundaries R V f p i k x v; have h : B.projection.f n (push R f n z) = B.projection.f n x-B.projection.f n ((singularComplex R Y).d n u) := (show B.projection.f n (x-boundary R n u) = _ from B.projection_eq_iff.mpr e).symm.trans (map_sub (B.projection.f n) x ((singularComplex R Y).d n u))
 have w : B.projection.f n (push R f n z)∈ B.quotientComplex.cycles n := by rw [h]; exact Submodule.sub_mem _ t (B.projection.maps_cycles ((singularComplex R Y).d_mem_cycles n u))
 have a : A.projection.f n z ∈ A.quotientComplex.cycles n := by
   cases n with
   | zero=> simp
   | succ n=> erw [Subcomplex.projection_mem_cycles] at w ⊢; exact supportedIn_preimage R f i.isEmbedding (boundary R n z) (by erw [push_boundary]; exact w)
 refine ⟨_, a, -(B.projection.f _ u), ?_⟩; change B.quotientComplex.d n (-(B.projection.f _ u)) = B.projection.f n (push R f n z)-B.projection.f n x; erw [h, map_neg, ← B.projection.comm]; abel

end Relative
end

end OAI.Topology.SingularHomology

namespace OAI.Topology.SingularHomology

open Set Function _root_.Topology Filter Chains unitInterval
noncomputable section
variable (R : Type*) [CommRing R] {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]
  {f g : C(X, Y)}
namespace Prism

def prism : CosemisimplicialSpace.{0} :=
 { X := fun n => I × Simplex n
   coface := fun i => ContinuousMap.prodMk .fst ((facet i).comp .snd)
   coface_comp := fun _ _ a => ContinuousMap.ext fun w => Prod.ext rfl (DFunLike.congr_fun (facet_facet a) w.2) }

private instance contractible_simplex (n) : ContractibleSpace (Simplex n) :=
  (Analysis.FunctionSimplex.convex_stdSimplex ℝ _).contractibleSpace
    ⟨_, (vertex (0 : Fin (n+1))).prop⟩

private instance contractible_interval : ContractibleSpace I :=
  (convex_Icc (𝕜 := ℝ) 0 (1 : ℝ)).contractibleSpace (nonempty_Icc.mpr zero_le_one)

private lemma nullhomotopic_id (n) : (ContinuousMap.id (prism.X n)).Nullhomotopic :=
  id_nullhomotopic (I× Simplex n)

def contractions : prism.Contractions :=
  ⟨fun n => (nullhomotopic_id n).choose, fun n => (nullhomotopic_id n).choose_spec.some⟩

def slice (t : I) (n) : SingularSimplex (I× Simplex n) n :=
  ContinuousMap.prodMk (.const _ t) (.id _)

def sliceChains (t : I) : prism.CompatibleChains R where
 x n := generator (slice t n)
 boundary_eq_coboundary n := by rw (transparency := .default) [boundary_generator,prism.coboundary_apply R]; apply Finset.sum_congr rfl; intro i w; exact DFunLike.congr_arg (LinearMap.lsmul R (Chains R (prism.X (n+1)) n) ((-1:R)^i.val)) (push_generator R (prism.coface i) (slice t n)).symm

lemma augment_slice (t : I) : Chains.augment R ((sliceChains R t).x 0) = 1 :=
  augment_generator R (slice t 0)

variable (T : ContinuousMap.Homotopy f g)

def realization : prism.Realization X Y where
 act t := T.toContinuousMap.comp (ContinuousMap.prodMk ContinuousMap.fst (t.comp .snd))
 act_coface _ _ := rfl

lemma chainMap_slice (i : I) (z : C(X, Y)) (h : ∀ x, T (i, x) = z x) :
    (realization T).chainMap (sliceChains R i) = inducedMap R z := by
 apply ChainMap.ext; funext n; apply hom_ext; intro w; change (realization T).evaluate _ (generator w) = push R z n _; rw [CosemisimplicialSpace.Realization.evaluate_generator]; change push _ ((realization T).act w) _ (generator (slice i n)) = _; erw [push_generator, push_generator]; exact congrArg _ (ContinuousMap.ext fun s => h (w s))

lemma chainMap_zero : (realization T).chainMap (sliceChains R 0) = inducedMap R f :=
  chainMap_slice R T _ f (by simp)

lemma chainMap_one : (realization T).chainMap (sliceChains R 1) = inducedMap R g :=
  chainMap_slice R T _ g (by simp)

def chainHomotopy :
    ChainMap.Homotopy ((realization T).chainMap (sliceChains R 0)) ((realization T).chainMap
        (sliceChains R 1)) :=
  (realization T).chainHomotopy (sliceChains R 0) (sliceChains R 1) contractions
    (by rw [augment_slice, augment_slice])

include T in
lemma homologyMap_eq (n) : (inducedMap R f).homologyMap n = (inducedMap R g).homologyMap n := by
  rw [← chainMap_zero R T, ← chainMap_one R T]; exact ChainMap.homologyMap_eq_of_homotopy _ _ (chainHomotopy R T) n

end Prism
namespace Homology

abbrev map (f : C(X, Y)) (n) : Homology R X n→ₗ[R] Homology R Y n := (inducedMap R f).homologyMap n

lemma map_comp (f : C(X, Y)) (g : C(Y, Z)) (n) :
    map R (g.comp f) n = (map R g n).comp (map R f n) := by
  simp only [map, inducedMap_comp, ChainMap.homologyMap_comp]

lemma map_id (X : Type*) [TopologicalSpace X] (n) :
    map R (ContinuousMap.id X) n = LinearMap.id := by
  rw [map, inducedMap_id, ChainMap.homologyMap_id]

lemma map_eq_of_homotopic (h : ContinuousMap.Homotopic f g) (n) : map R f n = map R g n :=
  Prism.homologyMap_eq R h.some n

theorem quasiIso_of_homotopy_inverse (f : C(X, Y)) (g : C(Y, X)) (u : (g.comp f).Homotopic (.id X))
    (v : (f.comp g).Homotopic (.id Y)) :
    (inducedMap R f).QuasiIso := by
 intro n; have l : (map R g n).comp (map R f n)=LinearMap.id:= by rw [← map_comp,map_eq_of_homotopic R u,map_id]
 have r : (map R f n).comp (map R g n)=LinearMap.id:= by rw [← map_comp,map_eq_of_homotopic R v,map_id]
 exact ⟨LeftInverse.injective (g := map R g n) (fun x => DFunLike.congr_fun l x),
     RightInverse.surjective (g := map R g n) (fun x => DFunLike.congr_fun r x)⟩

end Homology
end

end OAI.Topology.SingularHomology

namespace OAI.Topology.SingularHomology

open Set Function _root_.Topology Filter Chains unitInterval
noncomputable section
namespace Endpoints
variable (R : Type*) [CommRing R] {X : Type*} [TopologicalSpace X]

abbrev intervalHomeomorph := Analysis.FunctionSimplex.stdSimplexHomeomorphUnitInterval

def intervalSimplex : SingularSimplex (↥I) 1 := ⟨intervalHomeomorph, intervalHomeomorph.continuous⟩

private instance : Subsingleton (Simplex 0) :=
  inferInstanceAs (Subsingleton ↥(Analysis.FunctionSimplex.stdSimplex ℝ (Fin 1)))

lemma simplex_zero_eq_const (t : SingularSimplex X 0) : t = ContinuousMap.const _ (t (vertex 0)) :=
  ContinuousMap.ext fun x => by rw [Subsingleton.elim x (vertex 0)]; rfl

lemma facet_zero (p : SingularSimplex X 1) :
    p.comp (facet 0) = ContinuousMap.const _ (p (vertex 1)) :=
  (simplex_zero_eq_const _).trans (by rw [ContinuousMap.comp_apply, facet_vertex]; rfl)

lemma facet_one (p : SingularSimplex X 1) :
    p.comp (facet 1) = ContinuousMap.const _ (p (vertex 0)) :=
  (simplex_zero_eq_const _).trans (by rw [ContinuousMap.comp_apply, facet_vertex]; rfl)

abbrev pointChain (x : X) : Chains R X 0 := generator (ContinuousMap.const _ x)

lemma boundary_interval (p : C(↥I, X)) :
    boundary R 0 (generator (p.comp intervalSimplex)) = pointChain R (p 1)-pointChain R (p 0) := by
 rw [boundary_generator, Fin.sum_univ_two, facet_zero, facet_one]; change _ = pointChain R ((p.comp intervalSimplex) (vertex 1))-pointChain R ((p.comp intervalSimplex) (vertex 0)); simp [pointChain, sub_eq_add_neg]

abbrev pathChain {x y : X} (p : Path x y) : Chains R X 1 :=
  generator (p.toContinuousMap.comp intervalSimplex)

lemma boundary_pathChain {x y : X} (p : Path x y) :
    boundary R 0 (pathChain R p) = pointChain R y-pointChain R x := by
  unfold pathChain; rw [boundary_interval, p.coe_toContinuousMap, p.source, p.target]

variable [PathConnectedSpace X]

private def chosenPath (x y : X) : Path x y := (PathConnectedSpace.joined x y).some

def pathLift (x : X) : Chains R X 0 →ₗ[R] Chains R X 1 :=
  linearExtend fun f => pathChain R (chosenPath x (f (vertex 0)))

lemma pathLift_pointChain (x y : X) :
    pathLift R x (pointChain R y) = pathChain R (chosenPath x y) :=
  linearExtend_generator _ _

lemma boundary_pathLift (x : X) (c : Chains R X 0) :
    boundary R 0 (pathLift R x c) = c-Chains.augment R c • pointChain R x := by
 refine DFunLike.congr_fun (show (boundary R 0).comp (pathLift R x) = LinearMap.id-(LinearMap.toSpanSingleton R _ (pointChain R x)).comp (Chains.augment R) from hom_ext ?_) c; intro t; generalize e : t (vertex 0) = y; rw [(simplex_zero_eq_const t).trans (congrArg (ContinuousMap.const _) e)]; simp only [LinearMap.comp_apply, LinearMap.sub_apply, augment_generator, LinearMap.toSpanSingleton_apply, one_smul]; exact (by rw [← pointChain, pathLift_pointChain, boundary_pathChain]; rfl)

end Endpoints
namespace Homology
open Endpoints
variable (R : Type*) [CommRing R] {X : Type*} [TopologicalSpace X]

def augment : Homology R X 0 →ₗ[R] R :=
  ((singularComplex R X).boundariesInCycles 0).liftQ ((Chains.augment R).comp
      (((singularComplex R X).cycles 0).subtype : ((singularComplex R X).cycles 0) →ₗ[R] Chains R X
        0)) (fun ⟨_, h⟩ (v :
        _) => by obtain ⟨x, e⟩ := v; subst_vars; exact Chains.augment_boundary R x)

lemma augment_cycleClass (x h) :
    Homology.augment R ((singularComplex R X).cycleClass x h) = Chains.augment R x := rfl

variable (X)

def equivOfPathConnected [PathConnectedSpace X] : Homology R X 0 ≃ₗ[R] R :=
  LinearEquiv.ofBijective (Homology.augment R) (by
 let x : X := Classical.arbitrary X; constructor
 · apply LinearMap.ker_eq_bot.mp; apply eq_bot_iff.mpr; intro c t; obtain ⟨c, h, rfl⟩ := (singularComplex R X).exists_representative _ c; rw [Submodule.mem_bot, Complex.cycleClass_eq_zero_iff]; change Chains.augment R c = 0 at t; exact ⟨Endpoints.pathLift R x c, by change boundary R 0 _ = c; rw (transparency := .default) [Endpoints.boundary_pathLift, t, zero_smul, sub_zero]⟩
 intro r; refine ⟨r • ((singularComplex R X).cycleClass (pointChain R x) ((singularComplex R X).mem_cycles_zero _)), ?_⟩; rw (transparency := .default) [map_smul, augment_cycleClass, augment_generator]; exact mul_one _)

end Homology
namespace Endpoints
variable (R : Type*) [CommRing R] {X : Type*} [TopologicalSpace X] {x y z : X}

variable (p : Path x y) (q : Path y z)

private instance : ContractibleSpace I :=
  (convex_Icc (𝕜 := ℝ) 0 (1 : ℝ)).contractibleSpace (nonempty_Icc.mpr zero_le_one)

end Endpoints
end

end OAI.Topology.SingularHomology

namespace OAI.Topology.SingularHomology

open Function Set _root_.Topology Chains
noncomputable section
variable {R : Type*} [CommRing R]
namespace ExactPair
variable {M N P : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
 [Module R M] [Module R N] [Module R P]
variable {f : M →ₗ[R] N} {g : N →ₗ[R] P}

lemma eq_zero_of_subsingleton_source [Subsingleton M] (f : M→ₗ[R] N) : f = 0 :=
  LinearMap.ext fun x => by rw [Subsingleton.elim x 0]; simp

lemma eq_zero_of_subsingleton_target [Subsingleton N] (f : M→ₗ[R] N) : f = 0 :=
  LinearMap.ext fun _ => Subsingleton.elim ..

lemma injective_of_subsingleton (e : Exact f g) [Subsingleton M] : Injective g :=
  (LinearMap.injective_iff_eq_zero_of_exact e).mpr (eq_zero_of_subsingleton_source f)

lemma surjective_of_subsingleton (e : Exact f g) [Subsingleton P] : Surjective f :=
  (LinearMap.surjective_iff_eq_zero_of_exact e).mpr (eq_zero_of_subsingleton_target g)

def equivKer (e : Exact f g) (h : Injective f) : M ≃ₗ[R] LinearMap.ker g :=
     (LinearEquiv.ofInjective f h).trans (LinearEquiv.ofEq _ _ e.linearMap_ker_eq.symm)

end ExactPair
namespace Homology
variable (R) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

lemma augment_map (f : C(X, Y)) (x) : Homology.augment R (map R f 0 x) = Homology.augment R x := by
  obtain ⟨c, h, rfl⟩ := (singularComplex R X).exists_representative _ x; exact augment_push ..

lemma injective_map_zero [PathConnectedSpace X] (f : C(X, Y)) : Injective (map R f 0) :=
  fun x y t => (equivOfPathConnected R X).injective ((augment_map R f x).symm.trans
      ((congrArg (Homology.augment R) t).trans (augment_map R f y)))

def pointClass (x : X) : Homology R X 0 :=
  (singularComplex R X).cycleClass (Endpoints.pointChain R x)
    ((singularComplex R X).mem_cycles_zero _)

lemma surjective_map_zero [PathConnectedSpace Y] [Nonempty X] (f : C(X, Y)) :
    Surjective (map R f 0) := by
 intro v; let x : X := Classical.arbitrary X; refine ⟨(equivOfPathConnected R Y v) • pointClass R x, (equivOfPathConnected R Y).injective ?_⟩; change Homology.augment R (map R f 0 _) = _; rw [augment_map, map_smul, show Homology.augment R (pointClass R x) = 1 from augment_generator ..]; exact mul_one _

lemma bijective_map_zero [PathConnectedSpace X] [PathConnectedSpace Y] (f : C(X, Y)) :
    Bijective (map R f 0) :=
  ⟨injective_map_zero R f, surjective_map_zero R f⟩

lemma quasiIso_of_acyclic [ContractibleSpace X] [ContractibleSpace Y] (f : C(X, Y)) :
    (inducedMap R f).QuasiIso := by
 intro n; cases n with
 | zero=> exact bijective_map_zero R f
 | succ n=> have : Subsingleton ((singularComplex R X).Homology (n+1)):=Chains.subsingleton_of_contractible ..; have : Subsingleton ((singularComplex R Y).Homology (n+1)):=Chains.subsingleton_of_contractible ..; exact ⟨fun x y _=>Subsingleton.elim ..,fun x=>⟨0,Subsingleton.elim ..⟩⟩

end Homology
namespace Relative
variable (R) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable (U : Set X)

abbrev subspaceEquiv (n) :
    SingularHomology.Homology R (↥U) n ≃ₗ[R] (supportedComplex R U).complex.Homology n :=
  Excision.subspaceEquiv ..

lemma inclusion_subspaceEquiv (n x) :
    (supportedComplex R U).inclusion.homologyMap n (subspaceEquiv R U n x) =
      Homology.map R (inclusion U) n x := by
  unfold Homology.map; rw [← inclusion_comp_subspaceMap, ChainMap.homologyMap_comp]; rfl

abbrev Homology (n) := (Relative.complex R U).Homology n

lemma injective_inclusion_zero [PathConnectedSpace (↥U)] :
    Injective ((supportedComplex R U).inclusion.homologyMap 0) := by
 intro x y h; obtain ⟨x, rfl⟩ := (subspaceEquiv R U 0).surjective x; obtain ⟨y, rfl⟩ := (subspaceEquiv R U 0).surjective y; exact congrArg _ (Homology.injective_map_zero R (inclusion U) (by rwa [inclusion_subspaceEquiv, inclusion_subspaceEquiv] at h))

lemma surjective_inclusion_zero [Nonempty (↥U)] [PathConnectedSpace X] :
    Surjective ((supportedComplex R U).inclusion.homologyMap 0) := by
 intro x; obtain ⟨x, rfl⟩ := Homology.surjective_map_zero R (inclusion U) x; exact ⟨_, inclusion_subspaceEquiv R U 0 x⟩

lemma subsingleton_supported_homology [ContractibleSpace (↥U)] (n) :
    Subsingleton ((supportedComplex R U).complex.Homology (n+1)) := by
  have : Subsingleton (SingularHomology.Homology R (↥U) (n+1)) := subsingleton_of_contractible ..; exact (subspaceEquiv R U _).symm.injective.subsingleton

def connectingEquiv [ContractibleSpace X] (n : ℕ) :
    Relative.Homology R U (n+2) ≃ₗ[R] SingularHomology.Homology R (↥U) (n+1) :=
  (LinearEquiv.ofBijective ((supportedComplex R U).shortExact.connecting (n+1)) (by
 have : Subsingleton ((singularComplex R X).Homology (n+1)) := subsingleton_of_contractible ..; have : Subsingleton ((singularComplex R X).Homology (n+2)) := subsingleton_of_contractible ..; exact ⟨ExactPair.injective_of_subsingleton ((supportedComplex R U).shortExact.exact_right _), ExactPair.surjective_of_subsingleton ((supportedComplex R U).shortExact.exact_left _)⟩)).trans (subspaceEquiv R U _).symm

lemma bijective_projection [ContractibleSpace (↥U)] (n) :
    Bijective ((supportedComplex R U).projection.homologyMap (n+1)) := by
 have b : Subsingleton ((supportedComplex R U).complex.Homology (n+1)) := subsingleton_supported_homology R U n; apply And.intro (ExactPair.injective_of_subsingleton ((supportedComplex R U).shortExact.exact_middle _)); apply (LinearMap.surjective_iff_eq_zero_of_exact ((supportedComplex R U).shortExact.exact_right n)).mpr; cases n with
 | zero=> exact (LinearMap.injective_iff_eq_zero_of_exact ((supportedComplex R U).shortExact.exact_left 0)).mp (injective_inclusion_zero R U)
 | succ n=> have := subsingleton_supported_homology R U n; exact ExactPair.eq_zero_of_subsingleton_target _

lemma subsingleton_zero [Nonempty (↥U)] [PathConnectedSpace X] :
    Subsingleton (Relative.Homology R U 0) := by
 have h := (LinearMap.surjective_iff_eq_zero_of_exact ((supportedComplex R U).shortExact.exact_middle 0)).mp (surjective_inclusion_zero R U); refine ⟨fun a b => ?_⟩; obtain ⟨x, rfl⟩ := (supportedComplex R U).shortExact.surjective_zero a; obtain ⟨y, rfl⟩ := (supportedComplex R U).shortExact.surjective_zero b; rw [h]; rfl

lemma subsingleton_one [PathConnectedSpace (↥U)] [ContractibleSpace X] :
    Subsingleton (Relative.Homology R U 1) := by
 have : Subsingleton ((singularComplex R X).Homology 1) := Chains.subsingleton_of_contractible R 0; have h := ExactPair.injective_of_subsingleton ((supportedComplex R U).shortExact.exact_right 0); have w : (supportedComplex R U).shortExact.connecting 0 = 0 := (LinearMap.injective_iff_eq_zero_of_exact ((supportedComplex R U).shortExact.exact_left 0)).mp (injective_inclusion_zero R U); exact ⟨fun x y => h (by simp [w])⟩

variable (V : Set Y) (f : C(X, Y)) (h : MapsTo f U V)

def restrictMap : C(↥U,↥V) := ⟨MapsTo.restrict _ _ _ h, f.continuous.continuousOn.mapsToRestrict h⟩

set_option maxHeartbeats 1200000 in
lemma restrictMap_comm :
    (Subcomplex.restrictMap (f := SingularHomology.inducedMap R f) (A := supportedComplex R U)
        (F := supportedComplex R V) (push_supportedIn R f h)).comp (subspaceMap R U) =
      (subspaceMap R V).comp (SingularHomology.inducedMap R (restrictMap U V f h)) := by
 apply ChainMap.ext; funext n; apply LinearMap.ext; intro x; apply Subtype.ext; change push R f n (push R (inclusion U) n x) = push R (inclusion V) n (push R (restrictMap U V f h) n x); rw (transparency := .default) [push_comp, push_comp]; rfl

lemma quasiIso_of_pair (i : (SingularHomology.inducedMap R f).QuasiIso)
    (t : (SingularHomology.inducedMap R (restrictMap U V f h)).QuasiIso) :
    (Relative.inducedMap R U V f h).QuasiIso := by
 refine Subcomplex.quasiIso_quotientMap _ i ?_; intro n; let A:=Subcomplex.restrictMap (f:=SingularHomology.inducedMap R f) (A:=supportedComplex R U) (F:=supportedComplex R V) (push_supportedIn R f h); have H : (A.homologyMap n).comp ((subspaceMap R U).homologyMap n)=((subspaceMap R V).homologyMap n).comp ((SingularHomology.inducedMap R (restrictMap U V f h)).homologyMap n):= ChainMap.homologyMap_comm (restrictMap_comm ..) _; have q : Bijective ((A.homologyMap n).comp ((subspaceMap R U).homologyMap n)):= by rw [H]; exact (quasiIso_subspaceMap R V n).comp (t n)
 constructor
 · intro x y h; obtain ⟨x, rfl⟩ := (quasiIso_subspaceMap R U n).2 x; obtain ⟨y, rfl⟩ := (quasiIso_subspaceMap R U n).2 y; exact congrArg _ (q.1 h)
 intro x; obtain ⟨y, rfl⟩ := q.2 x; exact ⟨(subspaceMap R U).homologyMap n y, rfl⟩

lemma quasiIso_homeomorph (e : X ≃ₜ Y) (p : IsOpen V) :
    (Relative.inducedMap R (e ⁻¹' V) V e (fun _ h => h)).QuasiIso :=
  excision R (e : C(X, Y)) p e.isOpenEmbedding
    (by rw [show range (e : C(X, Y)) = univ from e.surjective.range_eq, univ_union])

end Relative
end

end OAI.Topology.SingularHomology
