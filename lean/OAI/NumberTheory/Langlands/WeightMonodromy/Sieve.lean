module

public import OAI.NumberTheory.Langlands.RowsFrame
public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Kernel
import OAI.NumberTheory.Langlands.WeightMonodromy.Interpolate
import OAI.LinearAlgebra.Langlands.MaxBasis
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Row basis in dense sets

A finite orbit argument for the sublevel estimate needed in generic divisibility.
Take a set of labels not exponentially sparse (in requested precision cost).
It contains a row frame at that cost: otherwise, passing samples through any of
a fixed family of rotations close to the identity, we could counterexample
the p-adic interpolation bound.

We use a span stabilization hypothesis: row values on smaller open subgroups
span as much as on their ambient open subgroup; and require high density
within the appropriate cosets.
-/


namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open Submodule

/-- Stabilized spans on the kernel of a finite quotient. -/
@[expose] public def StableOn {G K : Type} [Group G] [TopologicalSpace G] [NormedField K]
    (R : Rows G K) (H : OpenSubgroup G) : Prop :=
  ∀ J : OpenSubgroup G, J ≤ H → span K (R.row '' J) = span K (R.row '' H)

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Rows

open ArithmeticGeometry.Langlands LinearAlgebra.Langlands

open Generic

open Function Submodule Module
open scoped Classical

variable {K ι : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [Fintype ι]

omit [LocalFld K] [IsUltrametricDist K] in
private theorem post (L : (ι → K) →ₗ[K] K) (x : ι → K) :
    L x = x ⬝ᵥ fun i => L (Pi.basisFun K _ i) := by
  calc
    _ = L (∑ i, x i • Pi.basisFun K ι i) := by rw [sum_basisFun]
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul, dotProduct]

private theorem finance (α : Type) [Finite α] (v : α → ι → K)
    (hv : ∀ i, ‖v i‖ ≤ 1) (k : ℕ)
    (h : ∀ L : (ι → K) →ₗ[K] K, (∀ x, ‖L x‖ ≤ ‖x‖) →
      (∀ i, ‖L (v i)‖ ≤ (((resChar K).val : ℝ)^k)⁻¹) →
      ∀ j, ‖L (Pi.basisFun K _ j)‖ < 1) :
    ∃ r : ι → α, ApproxBasis (v ∘ r) k := by
  let e := Pi.basisFun K ι
  let c := ((resChar K).val : K)^k
  have hp := resChar_real_gt K
  have hp' : 0 < ((resChar K).val : ℝ)^k := pow_pos (by linarith) k
  have hc : ‖c‖ = (((resChar K).val : ℝ)^k)⁻¹ := by simp [c,norm_resChar,inv_pow]
  have hc0 : c ≠ 0 := norm_pos_iff.mp (by rw [hc]; positivity)
  let w : α ⊕ ι → ι → K := Sum.elim v (fun i => c • e i)
  let : TopologicalSpace (α ⊕ ι) := ⊥
  let : DiscreteTopology (α ⊕ ι) := ⟨rfl⟩
  obtain ⟨B,b,hB,hw⟩ := exists_basis_coord_norm_le_one e w (by
    apply top_unique
    rw [← e.span_eq]
    refine span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    rw [← inv_smul_smul₀ hc0 (e i)]
    exact smul_mem _ _ (subset_span ⟨.inr i, rfl⟩)) (fun _ => continuous_of_discreteTopology)
  let L (i : ι) := c • B.coord i
  have leq (i j : ι) : L i (e j) = B.coord i (w (.inr j)) :=
    (map_smul (B.coord i) c (e j)).symm
  have lt (i j : ι) : ‖L i (e j)‖ < 1 := by
    refine h (L i) (fun x => ?_) (fun a => ?_) j
    · have bnd : ‖fun j => L i (e j)‖ ≤ 1 :=
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j => by rw [leq]; exact hw _ _)
      rw [post]
      exact (norm_dotProduct_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) bnd)
    · change ‖c • B.coord i (w (.inl a))‖ ≤ _
      rw [norm_smul, ←hc]
      exact mul_le_of_le_one_right (norm_nonneg _) (hw _ _)
  have m (i : ι) : ∃ a, v a = B i := by
    rw [←hB]
    cases he : b i with
    | inl a => exact ⟨a,rfl⟩
    | inr j =>
      have := lt i j
      rw [leq, ←he, hB] at this
      simp at this
  choose r hr using m
  refine ⟨r, fun i => hv _, fun i => ⟨fun j => B.coord i (e j), ?_, fun j => ?_⟩⟩
  · refine (pi_norm_le_iff_of_nonneg hp'.le).mpr (fun j => ?_)
    have hh := lt i j
    change ‖c • B.coord i (e j)‖ < 1 at hh
    rw [norm_smul, hc, inv_mul_lt_iff₀ hp', mul_one] at hh
    exact hh.le
  · rw [comp_apply, hr, ← post]
    simp [Finsupp.single_apply]

variable {G : Type} [Group G] [TopologicalSpace G]
  (R : Rows G K)

/-- Spans stable on open subgroups. -/
@[expose] public def Spans : Prop :=
  ∀ H : OpenSubgroup G, span K (R.row '' H) = ⊤

variable [IsTopologicalGroup G] [CompactSpace G]

private theorem detect {H : OpenSubgroup G} (hs : StableOn R H) :
    ∃ (I : Type) (_ : Fintype I) (τ : I → G), (∀ i, τ i ∈ R.kernel 2) ∧
      ∃ d : ℕ, ∀ (h : G), h ∈ H → ∀ L : (R.ι → K) →ₗ[K] K, (∀ x, ‖L x‖ ≤ ‖x‖) →
        (∀ i, ‖L (R.row (τ i))‖ ≤ (((resChar K).val : ℝ)^d)⁻¹) →
        ‖L (R.row h)‖ < 1 := by
  let p := ((resChar K).val : ℝ)
  have hp : 1 < p := resChar_real_gt K
  let J := H ⊓ R.kernel 2
  let S := {x : G × (R.ι → K) | 1 ≤ ‖R.row x.1 ⬝ᵥ x.2‖}
  have Sc : IsClosed S := isClosed_le continuous_const (by
    have := R.continuous_row
    unfold dotProduct
    fun_prop)
  have c := (H.isClosed.isCompact.prod (isCompact_closedBall 0 1)).inter_right Sc
  let U (t : J × ℕ) := {x : G × (R.ι → K) | (p^t.2)⁻¹ < ‖R.row t.1 ⬝ᵥ x.2‖}
  obtain ⟨T,cov⟩ := c.elim_finite_subcover U
    (fun t => isOpen_lt continuous_const (by unfold dotProduct; fun_prop)) (by
      rintro ⟨h,v⟩ ⟨⟨hh,-⟩,hn : 1 ≤ ‖R.row h ⬝ᵥ v‖⟩
      obtain ⟨g,hg⟩ : ∃ g : J, R.row g ⬝ᵥ v ≠ 0 := by
        by_contra! hz
        have eq : R.row h ⬝ᵥ v = 0 := by
          have hm : R.row h ∈ span K (R.row '' J) := by
            rw [hs J inf_le_left]; exact subset_span ⟨_,hh,rfl⟩
          generalize R.row h = x at hm ⊢
          induction hm using span_induction with
          | mem _ hm => obtain ⟨g,hg,rfl⟩ := hm; exact hz ⟨g,hg⟩
          | zero => simp
          | add _ _ _ _ e f => rw [add_dotProduct,e,f,add_zero]
          | smul _ _ _ e => rw [smul_dotProduct,e,smul_zero]
        norm_num [eq] at hn
      obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (‖R.row g ⬝ᵥ v‖)⁻¹ hp
      exact Set.mem_iUnion.mpr ⟨(g,d), (inv_lt_of_inv_lt₀ (norm_pos_iff.mpr hg) hd)⟩)
  refine ⟨T,inferInstance,fun i => i.val.1, fun i => (OpenSubgroup.mem_inf.mp i.val.1.prop).2,
    T.sup Prod.snd, fun h hh L hL ht => ?_⟩
  rw [post]
  by_contra! hn
  let v := fun i => L (Pi.basisFun K _ i)
  have hv : ‖v‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    (fun i => (hL _).trans (norm_basisFun ..).le)
  obtain ⟨t,htT,hl⟩ := Set.mem_iUnion₂.mp
    (cov (a := (h,v)) ⟨⟨hh,by simpa using hv⟩,hn⟩)
  change (p^t.2)⁻¹ < ‖R.row t.1 ⬝ᵥ v‖ at hl
  have he := ht ⟨t,htT⟩
  rw [post] at he
  exact hl.not_ge (he.trans (inv_anti₀ (by positivity)
    (pow_le_pow_right₀ hp.le (Finset.le_sup htT))))

/-- Row basis from returns at dense finite sets of labels. -/
public theorem sieve {H : OpenSubgroup G} (hs : StableOn R H) :
    ∃ d r : ℕ, ∀ (A : Type) [Group A] [Fintype A] (f : G →* A)
      (s : R.ι → Finset A), (∀ j, ∀ x ∈ s j, ∃ g, f g = x ∧ g * (R.frame j)⁻¹ ∈ H) →
      ∀ M k : ℕ, (∀ j, Fintype.card A * d * r < M * (s j).card) →
        (((resChar K).val : ℝ)^k)⁻¹ * M^d ≤ (((resChar K).val : ℝ)^d)⁻¹ →
        ∃ g : R.ι → G, (∀ i, ∃ j, f (g i) ∈ s j) ∧ ApproxBasis (R.row ∘ g) k := by
  obtain ⟨I,_,τ,hτ,d,hd⟩ := detect R hs
  refine ⟨d, Fintype.card I, fun A _ _ f s sr M k hden he => ?_⟩
  let m : A →* Equiv.Perm A := MulAction.toPermHom ..
  choose x hx ht using fun j =>
    Interpolate.returns (s j) (fun i => m (f (τ i))) d M (hden j)
  choose g hg gm using fun j => sr j _ (hx j)
  choose t tc th using ht
  let α := Σ j, Σ i, ↥(t j i)
  let val (u : α) := τ u.2.1 ^ u.2.2.val * g u.1
  have vm (u : α) : ∃ j, f (val u) ∈ s j := by
    refine ⟨u.1, ?_⟩
    have h := (th u.1 u.2.1 u.2.2 u.2.2.prop).2
    rw [← map_pow] at h
    unfold val
    rw [map_mul, map_pow,hg]
    exact h
  let p := ((resChar K).val : ℝ)
  let δ := (p^k)⁻¹
  have hδ : 0 ≤ δ := by
    have := resChar_real_gt K
    unfold δ p
    positivity
  suffices fin : ∃ r : R.ι → α, ApproxBasis (R.row ∘ val ∘ r) k by
    obtain ⟨r, hr⟩ := fin
    exact ⟨_, fun i => vm (r i), hr⟩
  refine finance α (R.row ∘ val) (fun u => R.norm_row_le _) k
    (fun L hL hv j => ?_)
  have hm : 0 < M := Nat.pos_of_ne_zero (by
    rintro rfl
    have := hden j
    simp at this)
  let h := (g j * (R.frame j)⁻¹)⁻¹
  have eq : R.right (g j) (R.row h) = Pi.basisFun K _ j := by simp [R.right_row,h,R.row_frame]
  rw [←eq]
  refine hd h (H.inv_mem (gm j)) (L.comp (R.right (g j)))
    (fun x => (hL _).trans (R.norm_right ..).le) (fun i => ?_)
  rw [LinearMap.comp_apply, R.right_row]
  have hT (x) : ‖R.act (τ i) x - x‖ ≤ ‖x‖ / p^2 := by
    have h := (mem_kernel.mp (hτ i)).norm_act_sub x
    rw [map_one, mul_comm, ←div_eq_mul_inv] at h
    exact h
  rw [← R.act_row]
  refine (Interpolate.orbit _ L (R.row (g j)) (R.norm_row_le _) hL hT hm hδ d (t j i) (tc j i)
    (fun a ha => ⟨(th j i a ha).1, ?_⟩)).trans (max_le le_rfl he)
  rw [← map_pow, R.act_row]
  exact hv ⟨j,i,a,ha⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Rows
