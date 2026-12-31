module

public import OAI.NumberTheory.Langlands.After
import OAI.NumberTheory.Langlands.FiniteProjective.DualBasis
import OAI.NumberTheory.Langlands.FiniteProjective.AlgebraBasic

/-! # Dual basis methods for lattices -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

section
variable {R S M N ι : Type} [CommRing R] [CommRing S] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module S N] [Fintype ι] {σ : R →+* S}

/-- If elements and linear functionals on the target form a dual basis,
and both come from the source, we have a base change. -/
lemma dual_pair_of_injective {f : M →ₛₗ[σ] N} (hi : Function.Injective σ)
    (hf : Function.Injective f) (v : ι → M) (d : ι → N →ₗ[S] S)
    (h : ∀ x, ∑ i, d i x • f (v i) = x)
    (hreg : ∀ i x, ∃ a, σ a = d i (f x)) :
    FiniteProjective R M ∧ IsBC f := by
  choose c hc using hreg
  have hv (x) : ∑ i, c i x • v i = x := by
    apply hf
    simp only [map_sum, map_smulₛₗ, hc, h]
  constructor
  · let g (i) : M →ₗ[R] R :=
      { toFun := c i
        map_add' := fun _ _ ↦ hi (by simp [hc])
        map_smul' := fun _ _ ↦ hi (by simp [hc]) }
    apply (FiniteProjective.of_instances R (ι → R)).retract (LinearMap.pi g)
      (Fintype.linearCombination R v)
    ext x
    exact hv x
  · intro P _ _ g
    refine ⟨∑ i, (d i).smulRight (g (v i)), fun x ↦ ?_, fun g' hg' ↦ ?_⟩
    · rw [LinearMap.sum_apply]
      simp only [LinearMap.smulRight_apply, ← hc, ← map_smulₛₗ, ← map_sum, hv]
    · ext x
      rw [LinearMap.sum_apply]
      simp only [LinearMap.smulRight_apply, ← hg', ← map_smul, ← map_sum, h]

lemma IsBC.in_range_dual {f : M →ₛₗ[σ] N} (hf : IsBC f) (hp : FiniteProjective R M)
    (x : N) (h : ∀ d : N →ₗ[S] S, (∀ y, d (f y) ∈ σ.range) → d x ∈ σ.range) :
    ∃ y, f y = x := by
  obtain ⟨n,v,c,hv⟩ := hp.exists_dual_basis
  let d (i) := hf.lift (σ.toSemilinearMap.comp (c i))
  have hd (i y) : d i (f y) = σ (c i y) := hf.lift_apply _ _
  have e : ∑ i, (d i).smulRight (f (v i)) = LinearMap.id := by
    apply hf.ext
    intro y
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, hd, ← map_smulₛₗ,
      ← map_sum, hv, LinearMap.id_coe, id_eq]
  choose a ha using fun i ↦ show ∃ a, σ a = d i x from h _ (fun y ↦ ⟨_,(hd i y).symm⟩)
  refine ⟨∑ i, a i • v i, ?_⟩
  simpa only [map_sum, map_smulₛₗ, ha, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.id_apply]
    using DFunLike.congr_fun e x

end

namespace LatticeModifications.Lat
open AG

variable {p n : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [ZeroCast R p] [PerfectRing R p]
  {ι : Type} [Fintype ι]

omit [ZeroCast R p] [PerfectRing R p] in
lemma span_regular (d : Vec p n R →ₗ[Ghost p R] Ghost p R) (s : Set (Vec p n R))
    (h : ∀ x ∈ s, d x ∈ (algebraMap (WittVector p R) _).range)
    {x} (hx : x ∈ Submodule.span (WittVector p R) s) :
    d x ∈ (algebraMap (WittVector p R) _).range := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact add_mem a b
  | smul a x _ hx =>
    rw [← algebraMap_smul (Ghost p R), map_smul, smul_eq_mul]
    exact mul_mem ⟨a,rfl⟩ hx

lemma exists_of_pair (v : ι → Vec p n R)
    (d : ι → Vec p n R →ₗ[Ghost p R] Ghost p R)
    (h : ∀ x, ∑ i, d i x • v i = x)
    (hr : ∀ i j, d i (v j) ∈ (algebraMap (WittVector p R) _).range) :
    ∃ L : Lat p n R, L.sub = Submodule.span _ (Set.range v) := by
  let M : Sub p n R := Submodule.span _ (Set.range v)
  let u (i) : M := ⟨v i, Submodule.subset_span ⟨i,rfl⟩⟩
  have hr' (i) (x : M) : d i x.val ∈ (algebraMap (WittVector p R) _).range :=
    span_regular (d i) _ (by rintro _ ⟨j,rfl⟩; exact hr i j) x.property
  obtain ⟨hp,hb⟩ := dual_pair_of_injective (f := inc M)
    (Ghost.witt_injective p R) Subtype.val_injective u d h hr'
  exact ⟨⟨M,rank_of_inc hb hp,hb⟩,rfl⟩

end LatticeModifications.Lat
end OAI.NumberTheory.Langlands
