module

public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Convex.PartitionOfUnity
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Module.Torsion.Field

namespace OAI

/-! Contracting complements of infinite codimension using dense convex subsets. -/

open Set Function Topology Filter Metric
open scoped unitInterval

set_option autoImplicit false

namespace Yamabe.Continuation.RationalCohomology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem lineHom {U : Set E} {f g : C(U,U)} {D : U → Set E}
    (hc : ∀ x, Convex ℝ (D x)) (hd : ∀ x, D x ⊆ U)
    (hf : ∀ x, (f x).val ∈ D x) (hg : ∀ x, (g x).val ∈ D x) :
    f.Homotopic g := by
  let h (p : I × U) := (1 - p.1.val) • (f p.2).val + p.1.val • (g p.2).val
  have hu (p : I × U) : h p ∈ U := hd p.2 (hc p.2 (hf _) (hg _)
    (sub_nonneg.mpr p.1.property.2) p.1.property.1 (sub_add_cancel _ _))
  have ch : Continuous h := by unfold h; fun_prop
  exact ⟨⟨⟨_,ch.subtype_mk hu⟩,
    fun x => Subtype.ext (show h (0,x) = _ by simp [h]),
    fun x => Subtype.ext (show h (1,x) = _ by simp [h])⟩⟩

private theorem contract_dense {U D : Set E} (ho : IsOpen U)
    (hd : D ⊆ U) (hc : Convex ℝ D) (h : Dense D) : ContractibleSpace U := by
  rcases (show U = univ ∨ Uᶜ.Nonempty by rw [Set.nonempty_compl]; exact em _) with rfl|hh
  · exact convex_univ.contractibleSpace univ_nonempty
  let r (x : U) := infDist (x : E) Uᶜ
  have rp (x) : 0 < r x := (ho.isClosed_compl.notMem_iff_infDist_pos hh).mp
    (not_not.mpr x.property)

  have cr : Continuous r := (continuous_infDist_pt _).comp continuous_subtype_val
  let b (x : U) := ball x.val (r x)
  have loc (x) : ∃ c, ∀ᶠ y in 𝓝 x, c ∈ b y ∩ D := by
    obtain ⟨c,hc,hx⟩ := h.exists_dist_lt x.val (rp x)
    rw [dist_comm] at hx
    refine ⟨c,?_⟩
    have op := isOpen_lt (continuous_const.dist continuous_subtype_val) cr
      (f := fun y : U => dist c y.val)
    filter_upwards [op.mem_nhds hx] with y hy
    exact ⟨hy,hc⟩
  obtain ⟨f,hf⟩ := exists_continuous_forall_mem_convex_of_local_const
    (fun _ => (convex_ball ..).inter hc) loc
  obtain ⟨c,hc'⟩ := h.nonempty
  let g : C(U,U) := ⟨_,f.continuous.subtype_mk fun x => hd (hf x).2⟩
  refine (contractible_iff_id_nullhomotopic _).mpr ⟨⟨c,hd hc'⟩,
    ContinuousMap.Homotopic.trans (g := g) ?_ ?_⟩
  · refine lineHom (D := b) (fun _ => convex_ball ..) ?_
      (fun x => mem_ball_self (rp x)) (fun x => (hf x).1)
    intro x
    exact fun y hy => not_not.mp (ball_infDist_subset_compl hy)
  · exact lineHom (fun _ => hc) (fun _ => hd) (fun x => (hf x).2) (fun _ => hc')

variable {X F : Type*} [AddCommGroup F] [Module ℝ F]

/-- Upper-triangular test values let us prescribe a linear functional. -/
private theorem separator (x : ℕ → X) (v : ℕ → X → F)
    (hne : ∀ n, v n (x n) ≠ 0) (hz : ∀ n k, k < n → v n (x k) = 0)
    (values : ℕ → ℝ) : ∃ l : (X → F) →ₗ[ℝ] ℝ, ∀ n, l (v n) = values n := by
  have lin : LinearIndependent ℝ v := by
    rw [linearIndependent_iff']
    intro s g h n hn
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have e := congrFun h (x n)
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply] at e
      rw [Finset.sum_eq_single_of_mem n hn] at e
      · exact (smul_eq_zero.mp e).resolve_right (hne n)
      · intro m hm hmn
        rcases hmn.lt_or_gt with lt|gt
        · rw [ih m lt hm, zero_smul]
        · rw [hz m n gt, smul_zero]
  obtain ⟨l,hl⟩ := ((Finsupp.linearCombination ℝ values).comp lin.repr).exists_extend
  refine ⟨l, fun n => ?_⟩
  refine (LinearMap.congr_fun hl ⟨v n, Submodule.subset_span (mem_range_self _)⟩).trans ?_
  rw [LinearMap.comp_apply, lin.repr_eq_single n _ rfl]
  simp

/--
If at any chosen point we can simultaneously detect all components of a
vector, while avoiding any prescribed finite set of other points, then the
space with all components nonzero is contractible (assuming open).

No completeness or separability is needed: choose a sequence of triangular
test vectors and, for each component, a linear functional (not continuous)
growing faster than their norms. We obtain a dense convex subset on which
all detections by these functionals are positive. A partition of unity
then homotopes the open space into that convex subset.
-/
public theorem contract_detect {ι : Type*} [Finite ι] [Infinite X]
    (p : ι → E →ₗ[ℝ] (X → F)) {U : Set E}
    (test : ∀ (x:X) (s : Set X), s.Finite → x ∉ s →
      ∃ v : E, ∀ i, p i v x ≠ 0 ∧ ∀ y ∈ s, p i v y = 0)
    (ho : IsOpen U)
    (mem : ∀ v, (∀ i, ∃ x, p i v x ≠ 0) → v ∈ U) :
    ContractibleSpace U := by
  let x : ℕ ↪ X := Infinite.natEmbedding X
  choose v hv using fun n => test (x n) (x '' Iio n)
    ((finite_Iio _).image _) (by rintro ⟨k,hk,e⟩; exact (ne_of_lt hk) (x.injective e))
  choose d hd using fun i => separator x (fun n => p i (v n))
    (fun n => (hv n i).1)
    (fun n k hk => (hv n i).2 _ ⟨k,hk,rfl⟩)
    (fun n => (‖v n‖ + 1) * n)
  let L i := (d i).comp (p i)
  refine contract_dense ho ?_ (convex_iInter (fun i =>
    (convex_Ioi (0:ℝ)).linear_preimage (L i))) ?_

  · intro w hw
    refine mem w fun i => ?_
    have hi : 0 < d i (p i w) := mem_iInter.mp hw i
    by_contra! h
    have : p i w = 0 := funext h
    rw [this, map_zero] at hi
    exact lt_irrefl _ hi
  · rw [Metric.dense_iff]
    intro w ε hε
    have : ∀ᶠ n : ℕ in atTop, ∀ i, -(L i w) / ε < n :=
      eventually_all.mpr fun i =>
        tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
    obtain ⟨n,hn⟩ := this.exists
    let c := ε / (‖v n‖ + 1)
    have pc : 0 < c := by unfold c; positivity
    have hc : c * (‖v n‖ + 1) = ε := div_mul_cancel₀ _ (by positivity)
    refine ⟨w + c • v n, ?_, mem_iInter.mpr (fun i => ?_)⟩
    swap
    · change 0 < L i _
      have e : L i (v n) = _ := hd i n
      rw [map_add, map_smul, e, smul_eq_mul, ← mul_assoc, hc, mul_comm ε, add_comm]
      exact neg_lt_iff_pos_add.mp ((div_lt_iff₀ hε).mp (hn i))
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos pc]
      rw [mul_add, mul_one] at hc
      exact hc ▸ lt_add_of_pos_right _ pc

end Yamabe.Continuation.RationalCohomology

end OAI
