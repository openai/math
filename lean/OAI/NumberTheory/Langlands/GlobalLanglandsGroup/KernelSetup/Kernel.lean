module

import Mathlib.Analysis.Normed.Operator.Extend

public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# A compact set of kernels

Part of the replacement for the Plancherel step of Paper 6. See also
`Extreme`.

We fix a representation on a **vector space** `V`, with a designated
generating family. (This way any linear relation in the starting
representation automatically persists.) We seek Hilbert realizations
with control on the generating vectors. There is a compact convex set
of positive semidefinite kernels classifying the **cyclic**
realizations; compactness uses a trace bound on the generators.
-/

open scoped ComplexConjugate InnerProductSpace
open Set

@[expose] public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

/-- Vector module with designated generators (`act` uses endomorphisms to avoid
extra module instances). -/
structure KernelSetup (A V ι : Type) [NormedRing A] [NormedAlgebra ℂ A]
    [AddCommGroup V] [Module ℂ V] where
  act : A →ₐ[ℂ] Module.End ℂ V
  gen : ι → V
  spans : Submodule.span ℂ {v : V | ∃ a i, act a (gen i) = v} = ⊤

namespace KernelSetup

variable {A V ι : Type} [NormedRing A] [NormedAlgebra ℂ A] [StarRing A]
    [AddCommGroup V] [Module ℂ V]
    (S : KernelSetup A V ι)

/-- Hilbert representation with vectors satisfying the relations in `V`. -/
structure Model where
  H : Type
  [normed : NormedAddCommGroup H]
  [inner : InnerProductSpace ℂ H]
  [complete : CompleteSpace H]
  rep : A →⋆ₐ[ℂ] H →L[ℂ] H
  contract (a) : ‖rep a‖ ≤ ‖a‖
  asVec : V →ₗ[ℂ] H
  rep_asVec (a v) : rep a (asVec v) = asVec (S.act a v)

attribute [instance] Model.normed Model.inner Model.complete

/-- Conditions on the kernel, with trace truncated over each finite set of
generators. -/
@[mk_iff]
structure IsKernel (B : ℝ) (K : V → V → ℂ) : Prop where
  conj_symm (x y) : conj (K y x) = K x y
  re_nonneg (x) : 0 ≤ (K x x).re
  add_left (x y z) : K (x + y) z = K x z + K y z
  smul_left (x y) (c : ℂ) : K (c • x) y = conj c * K x y
  adj (a x y) : K (S.act (star a) x) y = K x (S.act a y)
  le (a x) : (K (S.act a x) (S.act a x)).re ≤ ‖a‖ ^ 2 * (K x x).re
  bound (t : Finset ι) : ∑ i ∈ t, (K (S.gen i) (S.gen i)).re ≤ B

/-- Compact convex set of kernels. -/
def kernels (B : ℝ) : Set (V → V → ℂ) := {K | S.IsKernel B K}

namespace Model
variable {S} (M : S.Model)

noncomputable def kernel (x y : V) : ℂ := ⟪M.asVec x, M.asVec y⟫_ℂ

lemma kernel_re (x : V) : (M.kernel x x).re = ‖M.asVec x‖ ^ 2 :=
  inner_self_eq_norm_sq (𝕜 := ℂ) (M.asVec x)

lemma norm_rep_le (a : A) (x : M.H) : ‖M.rep a x‖ ≤ ‖a‖ * ‖x‖ :=
  (M.rep a).le_of_opNorm_le (M.contract a) _

lemma isKernel {B : ℝ} (h : ∀ t : Finset ι, ∑ i ∈ t, ‖M.asVec (S.gen i)‖ ^ 2 ≤ B) :
    S.IsKernel B M.kernel where
  conj_symm x y := inner_conj_symm _ _
  re_nonneg x := by rw [M.kernel_re]; positivity
  add_left x y z := by rw [kernel, map_add, inner_add_left]; rfl
  smul_left x y c := by rw [kernel, map_smul, inner_smul_left]; rfl
  adj a x y := by
    rw [kernel, kernel, ← M.rep_asVec, ← M.rep_asVec, map_star]
    exact ContinuousLinearMap.adjoint_inner_left _ _ _
  le a x := by
    rw [M.kernel_re, M.kernel_re, ← M.rep_asVec, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (M.norm_rep_le _ _) _
  bound t := by simp_rw [M.kernel_re]; exact h t

end Model

variable {S} {B : ℝ} {K : V → V → ℂ}

lemma IsKernel.model_aux (h : S.IsKernel B K)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (j : V →ₗ[ℂ] E) (hj : DenseRange j)
    (hK : ∀ x y, ⟪j x, j y⟫_ℂ = K x y) :
    ∃ M : S.Model, M.kernel = K ∧ DenseRange M.asVec := by
  have hbound (a : A) (x : V) : ‖(j ∘ₗ S.act a) x‖ ≤ ‖a‖ * ‖j x‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, ← inner_self_eq_norm_sq (𝕜 := ℂ), LinearMap.comp_apply,
      ← inner_self_eq_norm_sq (𝕜 := ℂ) (j x), hK, hK]
    exact h.le _ _
  let T (a : A) := (j ∘ₗ S.act a).extendOfNorm j
  have ht (a : A) (x : V) : T a (j x) = j (S.act a x) :=
    LinearMap.extendOfNorm_eq hj ⟨_, hbound a⟩ _
  have hext {f g : E →L[ℂ] E} (hf : ∀ x, f (j x) = g (j x)) : f = g :=
    DFunLike.coe_injective (hj.equalizer f.continuous g.continuous (funext hf))
  have tstar (a : A) : T (star a) = star (T a) := by
    apply hext
    intro x
    apply ext_inner_right ℂ
    intro z
    induction z using hj.induction_on
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left, ht, ht,
      hK, hK, h.adj]
  let M : S.Model := {
    H := E
    rep := {
      toFun := T
      map_one' := hext fun x => by simp [ht]
      map_mul' := fun a b => hext fun x => by simp [ht, Module.End.mul_apply]
      map_zero' := hext fun x => by simp [ht]
      map_add' := fun a b => hext fun x => by simp [ht]
      commutes' := fun r => hext fun x => by simp [Algebra.algebraMap_eq_smul_one, ht]
      map_star' := tstar
    }
    contract := fun a => LinearMap.opNorm_extendOfNorm_le hj (norm_nonneg _) (hbound a)
    asVec := j
    rep_asVec := ht
  }
  exact ⟨M, funext fun x => funext (hK x), hj⟩

open UniformSpace in
lemma IsKernel.exists_model (h : S.IsKernel B K) :
    ∃ M : S.Model, M.kernel = K ∧ DenseRange M.asVec := by
  let c : PreInnerProductSpace.Core ℂ V := {
    inner := K
    conj_inner_symm := h.conj_symm
    re_inner_nonneg := h.re_nonneg
    add_left := h.add_left
    smul_left := h.smul_left
  }
  let : SeminormedAddCommGroup V :=
    InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore c
  exact h.model_aux Completion.toComplL.toLinearMap Completion.denseRange_coe
    (fun x y => Completion.inner_coe x y)

variable (S B)

lemma closed_kernels : IsClosed (S.kernels B) := by
  simp only [kernels, isKernel_iff, ofPred_forall, ofPred_and]
  repeat' apply IsClosed.inter
  all_goals
    repeat' apply isClosed_iInter; intro
    first | apply isClosed_le | apply isClosed_eq
    all_goals fun_prop

lemma gen_bound (M : S.Model) (h : S.IsKernel B M.kernel) (i : ι) :
    ‖M.asVec (S.gen i)‖ ≤ Real.sqrt B := by
  apply Real.le_sqrt_of_sq_le
  simpa only [Finset.sum_singleton, M.kernel_re] using h.bound {i}

omit [StarRing A] in
lemma induction_on {p : V → Prop} (x : V)
    (gen : ∀ a i, p (S.act a (S.gen i)))
    (zero : p 0) (add : ∀ x y, p x → p y → p (x + y))
    (smul : ∀ (c : ℂ) x, p x → p (c • x)) : p x := by
  refine Submodule.span_induction (p := fun y _ => p y) ?_ zero
    (fun y z _ _ => add y z) (fun c y _ => smul c y) (S.spans.ge Submodule.mem_top)
  rintro _ ⟨a, i, rfl⟩
  exact gen a i

lemma coord_bound (x : V) :
    ∃ C, ∀ M : S.Model, S.IsKernel B M.kernel → ‖M.asVec x‖ ≤ C := by
  induction x using S.induction_on with
  | gen a i =>
    refine ⟨‖a‖ * Real.sqrt B, fun M h => ?_⟩
    rw [← M.rep_asVec]
    exact (M.norm_rep_le _ _).trans <|
      mul_le_mul_of_nonneg_left (S.gen_bound _ M h i) (norm_nonneg _)
  | zero =>
    exact ⟨0, by simp⟩
  | add x y hx hy =>
    obtain ⟨C, hC⟩ := hx
    obtain ⟨D, hD⟩ := hy
    refine ⟨C + D, fun M h => ?_⟩
    rw [map_add]
    exact (norm_add_le _ _).trans (add_le_add (hC _ h) (hD _ h))
  | smul c x hx =>
    obtain ⟨C, hC⟩ := hx
    refine ⟨‖c‖ * C, fun M h => ?_⟩
    rw [map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (hC _ h) (norm_nonneg _)

theorem compact_kernels : IsCompact (S.kernels B) := by
  choose C hC using S.coord_bound B
  refine (isCompact_pi_infinite fun x => isCompact_pi_infinite fun y =>
    isCompact_closedBall (0 : ℂ) (C x * C y)).of_isClosed_subset (S.closed_kernels _) ?_
  intro K hK
  change S.IsKernel B K at hK
  obtain ⟨M, rfl, -⟩ := hK.exists_model
  intro x y
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul (hC x _ hK) (hC y _ hK) (norm_nonneg _)
      ((norm_nonneg _).trans (hC x _ hK)))

end KernelSetup

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
