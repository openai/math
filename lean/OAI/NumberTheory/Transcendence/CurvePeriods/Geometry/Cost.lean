module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Results
public import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Quotient

/-! # Global cost calculus

Cost comparisons under filtered linear maps, quotients and
restriction to a chart on a subspace.
Every test system admits a square replacement (a `BasisSystem`)
with identical filtration.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods

open Module Function Filter Arith
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {S : Marks K}
  {d e : Type}

namespace TestSystem

variable {A : TestSystem S d} {B : TestSystem S e}
  {E : LocalCoeff S}

@[implicit_reducible]
def comp (B : TestSystem S e) (f : (d → K) →ₗ[K] (e → K)) (hf : Injective f) :
    TestSystem S d where
  test v := (B.test v).comp f
  spans v := (B.spans v).comp hf

lemma DefinedOver.comp (h : B.DefinedOver E) (f : (d → K) →ₗ[K] (e → K)) (hf : Injective f) :
    (B.comp f hf).DefinedOver E :=
  fun v => (h v).comp f

lemma Pulls.refl (A : TestSystem S d) : A.Pulls A LinearMap.id :=
  fun _ => .refl _

lemma Pulls.trans {d' : Type} {C : TestSystem S d'} {f g}
    (h : A.Pulls B f) (k : B.Pulls C g) : A.Pulls C (g.comp f) :=
  fun v => (h v).trans (k v)

lemma pulls_comp (B : TestSystem S e) (f : (d → K) →ₗ[K] (e → K)) (hf : Injective f) :
    (B.comp f hf).Pulls B f :=
  fun v => (B.test v).pulls_comp f


lemma cost_bot (A : TestSystem S d) : A.cost ⊥ = 0 := by
  apply Finset.sum_eq_zero
  intro v _
  rw [(A.spans v).cost_bot,mul_zero]

section
variable [Finite d]

lemma cost_top (A : TestSystem S d) :
    A.cost ⊤ = ∑ v, v.val.weight * (A.test v).cost := by
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [(A.spans v).cost_top]

lemma cost_comp (B : TestSystem S e) (f : (d → K) →ₗ[K] (e → K))
    (hf : Injective f) (U : Submodule K (d → K)) :
    (B.comp f hf).cost U = B.cost (U.map f) := by
  refine Finset.sum_congr rfl fun v _ => ?_
  change _ * ((B.test v).comp (f.comp U.subtype)).cost = _
  rw [(B.spans v).cost_comp (f := f.comp U.subtype) (hf.comp U.subtype_injective),
    LinearMap.range_comp, Submodule.range_subtype]

lemma cost_comp_top (B : TestSystem S e) (f : (d → K) →ₗ[K] (e → K)) (hf : Injective f) :
    (B.comp f hf).cost ⊤ = B.cost (LinearMap.range f) := by
  rw [cost_comp, Submodule.map_top]

lemma Pulls.cost_ker_range {f} (h : A.Pulls B f) :
    A.cost (LinearMap.ker f) + B.cost (LinearMap.range f) ≤ A.cost ⊤ := by
  rw [cost_top]
  unfold cost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left ((h v).cost_ker_range (A.spans v) (B.spans v))
    v.val.weight_pos.le

/-- Filtered map defined on a subspace. -/
lemma cost_flag {U : Submodule K (d → K)} {f : U →ₗ[K] (e → K)}
    (h : ∀ v, ((A.test v).restrict U).Pulls (B.test v) f) :
    A.cost ((LinearMap.ker f).map U.subtype) + B.cost (LinearMap.range f) ≤ A.cost U := by
  unfold cost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ v.val.weight_pos.le
  have hi : Injective (U.subtype ∘ₗ (LinearMap.ker f).subtype) :=
    U.subtype_injective.comp (LinearMap.ker f).subtype_injective
  have hc := (A.spans v).cost_comp (V := LinearMap.ker f)
    (f := U.subtype ∘ₗ (LinearMap.ker f).subtype) hi
  rw [LinearMap.range_comp, Submodule.range_subtype] at hc
  rw [← hc]
  exact (h v).cost_ker_range ((A.spans v).restrict _) (B.spans v)

lemma Pulls.cost_map {f} (h : A.Pulls B f) (U : Submodule K (d → K)) :
    A.cost (U ⊓ LinearMap.ker f) + B.cost (U.map f) ≤ A.cost U := by
  have hp (v) := ((A.test v).pulls_restrict U).trans (h v)
  have hc := cost_flag (A := A) (B := B) hp
  rwa [LinearMap.ker_comp, Submodule.map_comap_eq, LinearMap.range_comp,
    Submodule.range_subtype] at hc

lemma Pulls.cost_id {T : TestSystem S d} (h : A.Pulls T LinearMap.id) (U) :
    T.cost U ≤ A.cost U := by
  simpa [cost_bot] using h.cost_map U

lemma Pulls.cost_eq {T : TestSystem S d} (h : A.Pulls T LinearMap.id)
    (k : T.Pulls A LinearMap.id) :
    A.cost = T.cost :=
  funext fun U => le_antisymm (k.cost_id U) (h.cost_id U)

lemma cost_le_diff {m : S → ℝ} (hm : ∀ v j, m v ≤ (A.test v).wt j)
    {U T : Submodule K (d → K)} (h : T ≤ U) :
    (∑ v, v.val.weight * m v) * (finrank K U - (finrank K T : ℝ)) ≤ A.cost U - A.cost T := by
  unfold cost
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [mul_assoc, ← mul_sub]
  exact mul_le_mul_of_nonneg_left ((A.spans v).cost_le_diff h (hm v)) v.val.weight_pos.le

lemma finite_cost (A : TestSystem S d) : (Set.range A.cost).Finite := by
  have h := Set.Finite.pi' (fun v => (A.spans v).finite_cost)
  refine (h.image (fun x => ∑ v, v.val.weight * x v)).subset ?_
  rintro _ ⟨U,rfl⟩
  exact ⟨fun v => ((A.test v).restrict U).cost, fun _ => ⟨U,rfl⟩, rfl⟩

lemma exists_quotient [Finite e] (h : A.DefinedOver E)
    {f : (d → K) →ₗ[K] (e → K)} (hf : Surjective f) :
    ∃ B : TestSystem S e, B.DefinedOver E ∧ A.Pulls B f ∧
      A.cost (LinearMap.ker f) + B.cost ⊤ = A.cost ⊤ := by
  choose T ht he hp hc using fun v => Tests.exists_quotient (A.spans v) (h v) hf
  refine ⟨⟨T,ht⟩, he, hp, ?_⟩
  rw [cost_top, cost_top]
  unfold cost
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← mul_add, ← hc]

end

/-! ## Greedy square replacement -/

lemma exists_basis [Fintype d] (A : TestSystem S d) :
    ∃ B : BasisSystem S d, A.Pulls B.toTest LinearMap.id ∧ B.toTest.Pulls A LinearMap.id ∧
      (∀ E, A.DefinedOver E → B.toTest.DefinedOver E) := by
  choose r hr using fun v => (A.spans v).exists_optimal' (finrank_fintype_fun_eq_card K).symm
  let T := fun v => (A.test v).sub (r v)
  let B : BasisSystem S d := {
    matrix v := (T v).matrix
    wt v := (T v).wt
    li v := (T v).matrix_li_iff.mpr (hr v).isBasis.2 }
  have ht (v) : B.toTest.test v = T v := (T v).ofMatrix_matrix
  exact ⟨B,
    fun v => by rw [ht]; exact (A.test v).pulls_sub (r v),
    fun v => by rw [ht]; exact (hr v).pulls,
    fun _ h v => by rw [ht]; exact (h v).sub (r v)⟩

end TestSystem

/-! ## Square systems -/

namespace BasisSystem
variable [Fintype d] (B : BasisSystem S d) {E : LocalCoeff S}

lemma cost :
    B.toTest.cost ⊤ = ∑ v, v.val.weight * ∑ i, B.wt v i := by
  rw [B.toTest.cost_top]
  refine Finset.sum_congr rfl fun v _ => ?_
  exact congrArg (_ * ·) (Tests.ofMatrix_cost K (B.li v) _)

lemma definedOver_iff :
    B.toTest.DefinedOver E ↔ ∀ v i j, B.matrix v i j ∈ E v :=
  forall_congr' fun _ => Tests.ofMatrix_definedOver _ _

variable {B}

lemma compound_definedOver (h : B.toTest.DefinedOver E) (k : ℕ) :
    (B.compound k).toTest.DefinedOver E := by
  rw [definedOver_iff] at h ⊢
  intro v I J
  rw [matrix_compound, Matrix.compound_apply, Matrix.det_apply']
  exact (E v).sum_mem fun _ _ => (E v).mul_mem (intCast_mem _ _)
    ((E v).prod_mem (fun _ _ => h v _ _))

end BasisSystem

/-- Number of k-subsets containing one given index (when n > 0). -/
def incidenceCard (n k : ℕ) : ℕ := n.choose k - (n-1).choose k

variable [Fintype d]

open Finset in
lemma sum_sum_powersetCard (k : ℕ) (f : d → ℝ) :
    (∑ I : Set.powersetCard d k, ∑ i ∈ I.val, f i) =
      incidenceCard (Fintype.card d) k * ∑ i, f i := by
  classical
  calc
    _ = ∑ I ∈ powersetCard k univ, ∑ i ∈ I, f i := by
      symm
      apply sum_subtype
      intro I
      simp
    _ = ∑ i, ∑ _I ∈ (powersetCard k univ).filter (i ∈ ·), f i :=
      sum_comm' (fun I i => by simp)
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      have hc := card_filter_add_card_filter_not (s := powersetCard k univ) (i ∈ ·)
      have he : (powersetCard k univ).filter (fun I => ¬i ∈ I) =
          powersetCard k (univ.erase i) := by ext; simp [subset_erase,and_comm]
      rw [he, card_powersetCard, card_powersetCard, card_erase_of_mem (mem_univ i),
        card_univ] at hc
      rw [sum_const, nsmul_eq_mul, incidenceCard, ← hc, Nat.add_sub_cancel]

lemma BasisSystem.cost_compound (B : BasisSystem S d) (k : ℕ) :
    (B.compound k).toTest.cost ⊤ =
      incidenceCard (Fintype.card d) k * B.toTest.cost ⊤ := by
  rw [cost, cost, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp_rw [wt_compound]
  rw [sum_sum_powersetCard, mul_left_comm]

end OAI.NumberTheory.Transcendence.CurvePeriods
