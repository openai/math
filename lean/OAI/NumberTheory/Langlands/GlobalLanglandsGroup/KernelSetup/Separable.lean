module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.KernelSetup.Model.SoftModel
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Countably many measurements determine a soft kernel

This supplies second countability for the Choquet representation.
-/

open MeasureTheory Set
open scoped InnerProductSpace

noncomputable section
namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.KernelSetup

variable {G V ι : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [SecondCountableTopology G]
    [AddCommGroup V] [Module ℂ V]
    {P : Source G} {S : KernelSetup P.A V ι} (M N : S.Model)

private def agree (x y : V) : Prop := ∀ g,
  ⟪M.asVec x, M.rep (P.orbit g) (M.asVec y)⟫_ℂ = ⟪N.asVec x, N.rep (P.orbit g) (N.asVec y)⟫_ℂ

private lemma mean_coeff (m : M.part = ⊤) (μ : ProbabilityMeasure G) (g : G) (x y : M.H) :
    ⟪x, M.rep (P.orbit g) (M.rep (P.meanA μ) y)⟫_ℂ =
      ∫ t, ⟪x, M.rep (P.orbit (g * t)) y⟫_ℂ ∂μ := by
  rw [M.rep_mean m, Source.mean_apply]
  simp only [map_mul]
  exact (((innerSL ℂ x).comp (M.rep _)).integral_comp_comm
    ((M.asSource m).integrable_orbit μ y)).symm

variable [IsTopologicalGroup G]

private lemma propagate (m : M.part = ⊤) (n : N.part = ⊤) (x : V) (h : ∀ i, agree M N x (S.gen i)) :
    ∀ y, agree M N x y := by
  let U : Submodule ℂ V := {
    carrier := {y | agree M N x y}
    zero_mem' := fun _ => by simp
    add_mem' := fun hy hz g => by simp only [map_add, inner_add_right, hy g, hz g]
    smul_mem' := fun _ _ hy g => by simp only [map_smul, inner_smul_right, hy g]
  }
  have stable : ∀ a, ∀ y ∈ U, S.act a y ∈ U := by
    refine P.induct ?_ ?_ ?_ ?_ ?_
    · intro μ y hy g
      rw [← M.rep_asVec, ← N.rep_asVec, mean_coeff M m, mean_coeff N n]
      exact integral_congr_ae (.of_forall fun _ => hy _)
    · intro z y hy
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
      exact U.smul_mem _ hy
    · intro a b ha hb y hy
      rw [map_add]
      exact U.add_mem (ha y hy) (hb y hy)
    · intro a b ha hb y hy
      rw [map_mul]
      exact ha _ (hb y hy)
    · change IsClosed {a | ∀ y ∈ U, agree M N x (S.act a y)}
      simp only [agree, ← M.rep_asVec, ← N.rep_asVec, ofPred_forall]
      exact isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_eq
          (continuous_const.inner ((M.rep _).continuous.comp (M.continuous_rep_apply _)))
          (continuous_const.inner ((N.rep _).continuous.comp (N.continuous_rep_apply _)))
  exact fun y => S.induction_on (p := fun z => z ∈ U) y (fun a i => stable a _ (h i))
    U.zero_mem (fun _ _ => U.add_mem) (fun c _ => U.smul_mem c)

private lemma determines (m : M.part = ⊤) (n : N.part = ⊤)
    (h : ∀ i j, agree M N (S.gen i) (S.gen j)) : M.kernel = N.kernel := by
  have symm (x y) (h : agree M N x y) : agree M N y x := by
    intro g
    rw [← inner_conj_symm, ← inner_conj_symm (N.asVec y)]
    exact congrArg _ (((M.asSource m).orbit_inner_left _ _ _).trans
      ((h _).trans ((N.asSource n).orbit_inner_left _ _ _).symm))
  funext x y
  simpa [Model.kernel] using propagate M N m n x
    (fun i => symm _ _ (propagate M N m n _ (h i) x)) y 1

public theorem secondCountable {B : ℝ} (orig : S.Model)
    (inj : Function.Injective orig.asVec)
    (bound : ∀ t : Finset ι, ∑ i ∈ t, ‖orig.asVec (S.gen i)‖ ^ 2 ≤ B)
    (full : ∀ M : S.Model, M.kernel ∈ S.kernels B → DenseRange M.asVec → M.part = ⊤) :
    SecondCountableTopology (S.kernels B) := by
  let I := {i | S.gen i ≠ 0}
  have : I.Countable :=
    (summable_of_sum_le (fun _ => sq_nonneg _) bound).countable_support.mono
      fun i hi => pow_ne_zero _ (norm_ne_zero_iff.mpr (fun h =>
        hi (inj (h.trans (map_zero _).symm))))
  have := this.to_subtype
  have := isCompact_iff_compactSpace.mp (S.compact_kernels B)
  let f (K : S.kernels B) (i j : I) (k : ℕ) :=
    K.val (S.gen i) (S.act (P.orbit (TopologicalSpace.denseSeq G k)) (S.gen j))
  have cont : Continuous f := continuous_pi fun _ => continuous_pi fun _ =>
    continuous_pi fun _ => (continuous_apply _).comp
      ((continuous_apply _).comp continuous_subtype_val)
  refine (cont.isClosedEmbedding ?_).isEmbedding.secondCountableTopology
  rintro ⟨K, hK⟩ ⟨L, hL⟩ e
  obtain ⟨M, rfl, dm⟩ := IsKernel.exists_model hK
  obtain ⟨N, rfl, dn⟩ := IsKernel.exists_model hL
  have m := full M hK dm
  have n := full N hL dn
  refine Subtype.ext (determines M N m n fun i j g => ?_)
  by_cases hi : S.gen i = 0
  · simp [hi]
  by_cases hj : S.gen j = 0
  · simp [hj]

  refine (TopologicalSpace.denseRange_denseSeq G).induction_on g (isClosed_eq
    (continuous_const.inner (M.cont_orbit _ (by rw [m]; trivial)))
    (continuous_const.inner (N.cont_orbit _ (by rw [n]; trivial)))) (fun k => ?_)
  rw [M.rep_asVec, N.rep_asVec]
  exact congrFun (congrFun (congrFun e ⟨i, hi⟩) ⟨j, hj⟩) k

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.KernelSetup
