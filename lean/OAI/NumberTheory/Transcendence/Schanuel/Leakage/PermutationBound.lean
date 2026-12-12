module

public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.AnalyticData
public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Growth

/-!
# Bands made of permutations: a completely bounded estimate

If each block of A belongs to the span of a fixed number of
permutation matrices, can expand

  A = ∑ coeff g ⊗ perm g,   ‖coeff g‖ ≤ C ‖A‖,

with C depending only on that number, *not* on permutation degree or
even mode count. Indeed the coefficients can be computed by testing single
entry slices against a finite set of patterns. This uniformity is useful
for bounding leakage at anchors.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open Matrix Metric Set Filter
open scoped Matrix.Norms.L2Operator Kronecker Topology
open Presentation Circuit
open Real (exp)

variable {G : Type} [Fintype G]

open scoped Classical

private def incidence (S : Set (Set G)) : Matrix S G ℂ :=
  Matrix.of fun s g => if g ∈ s.val then 1 else 0

private lemma selector (S : Set (Set G)) :
    ∃ M : Matrix G S ℂ, ∀ v : G → ℂ,
      incidence S *ᵥ M *ᵥ incidence S *ᵥ v = incidence S *ᵥ v := by
  let f := (incidence S).mulVecLin
  obtain ⟨s, hs⟩ := f.rangeRestrict.exists_rightInverse_of_surjective
    f.range_rangeRestrict
  obtain ⟨t, ht⟩ := s.exists_extend
  refine ⟨LinearMap.toMatrix' t, fun v => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  have he : t (incidence S *ᵥ v) = s (f.rangeRestrict v) :=
    DFunLike.congr_fun ht (f.rangeRestrict v)
  rw [he]
  exact congrArg Subtype.val (DFunLike.congr_fun hs (f.rangeRestrict v))

/-- Uniform cost of spelling an operator in a permutation band. -/
theorem perm_coefficients (G : Type) [Fintype G] :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ {Z m n : Type} [Fintype Z] [Fintype m] [Fintype n] [DecidableEq Z] [DecidableEq n]
        (p : G → Equiv.Perm Z)
        (A : Matrix (m × Z) (n × Z) ℂ),
        InBand (Submodule.span ℂ (range (fun g => (p g).pmat ℂ))) A →
        ∃ coeff : G → Matrix m n ℂ, (∀ g, ‖coeff g‖ ≤ C * ‖A‖) ∧
          A = ∑ g, coeff g ⊗ₖ (p g).pmat ℂ := by
  choose M hM using (fun S : Set (Set G) => selector S)
  obtain ⟨C, hC⟩ := (finite_range (fun t : Set (Set G) × G => ∑ s, ‖M t.1 t.2 s‖)).bddAbove
  refine ⟨max 1 C, le_max_left .., ?_⟩
  intro Z m n _ _ _ _ _ p A h
  let pattern := fun ab : Z × Z => { g | (p g).symm ab.1 = ab.2 }
  obtain ⟨S, hS⟩ : ∃ S, S = range pattern := ⟨_, rfl⟩
  let label (a b : Z) : S := ⟨pattern (a,b), hS.symm ▸ mem_range_self _⟩
  choose pair hp using (fun s : S => show s.val ∈ range pattern from hS ▸ s.property)
  let slice (s : S) := A.submatrix (fun i => (i,(pair s).1)) (fun j => (j,(pair s).2))
  let coeff (g : G) := ∑ s, M S g s • slice s
  refine ⟨coeff, ?_, ?_⟩
  · intro g
    apply (norm_sum_le ..).trans
    calc
      _ ≤ ∑ s, ‖M S g s‖ * ‖A‖ := by
        refine Finset.sum_le_sum fun s _ => ?_
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (l2_opNorm_submatrix_le
          (fun _ _ e => congrArg Prod.fst e) (fun _ _ e => congrArg Prod.fst e) A) (norm_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right ((hC (mem_range_self (S, g))).trans (le_max_right ..))
          (norm_nonneg _)
  ext ⟨i, a⟩ ⟨j, b⟩
  obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (h i j)
  have ent (a b : Z) (g : G) :
      (p g).pmat ℂ a b = incidence S (label a b) g := by
    simp [Equiv.pmat_apply, incidence, label, pattern]
  have slicev (a b : Z) :
      A (i,a) (j,b) = (incidence S *ᵥ v) (label a b) := by
    simpa only [mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ent,
      submatrix_apply, mul_comm] using congrArg (fun M => M a b) hv.symm
  have ce (g : G) :
      coeff g i j = (M S *ᵥ incidence S *ᵥ v) g := by
    simp only [coeff, slice, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, submatrix_apply,
      slicev]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [show label _ _ = s from Subtype.ext (hp s)]
  rw [slicev, ← hM]
  simp only [Matrix.sum_apply, kroneckerMap_apply, ent, ce]
  exact Finset.sum_congr rfl fun _ _ => mul_comm ..

variable {ι : Type} {w : ThermalScale ι}

theorem perm_coefficients_cloud (V M N : ThermalReg w) (p : G → ∀ i, Equiv.Perm (V i))
    (A : ∀ i, Matrix (M i × V i) (N i × V i) ℂ)
    (h : ∀ᶠ i in w.U, InBand (Submodule.span ℂ (range (fun g => (p g i).pmat ℂ))) (A i))
    {r : ℝ} (ha : Bound w A r) :
    ∃ coeff : G → ∀ i, Matrix (M i) (N i) ℂ, (∀ g, Bound w (coeff g) r) ∧
      ∀ᶠ i in w.U, A i = ∑ g, coeff g i ⊗ₖ (p g i).pmat ℂ := by
  obtain ⟨C,hC,go⟩ := perm_coefficients G
  obtain ⟨s, hs, ex⟩ := eventually_iff_exists_mem.mp
    (h.mono fun i hi => go (fun g => p g i) (A i) hi)
  choose! c hc using ex
  refine ⟨fun g i => c i g, fun g => ?_, ?_⟩
  · rw [← zero_add r]
    refine (bound_const w C).of_norm_le_mul ha ?_
    filter_upwards [hs] with i hi
    simpa [Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hC)] using (hc i hi).1 g
  · filter_upwards [hs] with i hi using (hc i hi).2

end OAI.NumberTheory.Transcendence.Schanuel.Leakage
