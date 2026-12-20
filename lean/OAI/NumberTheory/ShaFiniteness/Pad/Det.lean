module

public import OAI.NumberTheory.ShaFiniteness.Pad.Columns
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Determinant norm
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Ram
open OAI.NumberTheory.RankCircuits NumberField IntermediateField

variable {p : Nat.Primes} {K : Amb} [NumberField K] {e : Pad p}
open Real


private lemma cp_dvd {x y : cpInt p} (h : ‖(y : Cp p)‖ ≤ ‖(x : Cp p)‖) : x ∣ y := by
  rcases (norm_nonneg (x : Cp p)).lt_or_eq with hx|hx
  · exact ⟨⟨(y : Cp p) / x, show ‖_‖ ≤ 1 by rw [norm_div]; exact (div_le_one hx).mpr h⟩,
      Subtype.ext (mul_div_cancel₀ _ (norm_pos_iff.mp hx)).symm⟩
  · have : y = 0 := Subtype.ext (norm_le_zero_iff.mp (h.trans_eq hx.symm))
    rw [this]; exact dvd_zero _

private lemma det_dvd {ι R : Type} [DecidableEq ι] [Fintype ι] [CommRing R]
    (M N : Matrix ι ι R)
    (h : Submodule.span R (Set.range N.col) ≤ Submodule.span R (Set.range M.col)) :
    M.det ∣ N.det := by
  rw [← Matrix.range_mulVecLin M] at h
  choose x hx using fun i => LinearMap.mem_range.mp (h (Submodule.subset_span ⟨i,rfl⟩))
  let X : Matrix ι ι R := .of fun i j => x j i
  have : M * X = N := Matrix.ext fun i j => congrFun (hx j) i
  rw [← this, Matrix.det_mul]
  exact dvd_mul_right _ _


private lemma triang {ι R : Type} [Finite ι] [LinearOrder ι] [CommRing R]
    (S : Submodule R (ι → R)) (b : ι → (ι → R)) (hb : ∀ i, b i ∈ S)
    (ht : ∀ i j, j < i → b i j = 0)
    (hp : ∀ x ∈ S, ∀ i, (∀ j, j < i → x j = 0) → b i i ∣ x i) :
    Submodule.span R (Set.range b) = S := by
  let M := Submodule.span R (Set.range b)
  have step {x} (hn : x ∉ M) : ∃ i : ι, x i ≠ 0 ∧ ∀ j, j < i → x j = 0 := by
    have ne : x ≠ 0 := fun hz => hn (hz ▸ M.zero_mem)
    obtain ⟨i,hi,h⟩ := Set.exists_min_image {i | x i ≠ 0} id (Set.toFinite _)
      (Function.ne_iff.mp ne)
    exact ⟨i,hi,fun j hj => by_contra fun h' => hj.not_ge (h _ h')⟩
  apply le_antisymm (Submodule.span_le.mpr (Set.range_subset_iff.mpr hb))
  intro x hx
  by_contra hn
  obtain ⟨i,⟨y,hy,hm,hyz⟩,hi⟩ := Set.exists_max_image
    {i | ∃ y ∈ S, y ∉ M ∧ ∀ j, j < i → y j = 0} id (Set.toFinite _)
    (by obtain ⟨j,_,hj⟩ := step hn; exact ⟨j,x,hx,hn,hj⟩)
  obtain ⟨a,ha⟩ := hp y hy i hyz
  have hmn : y - a • b i ∉ M := fun h => hm (sub_add_cancel y (a • b i) ▸
    M.add_mem h (M.smul_mem a (Submodule.subset_span ⟨i,rfl⟩)))
  obtain ⟨j,hj,hjz⟩ := step hmn
  have hle : j ≤ i := hi j ⟨_,S.sub_mem hy (S.smul_mem a (hb i)),hmn,hjz⟩
  apply hj
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rcases hle.lt_or_eq with hjl|rfl
  · rw [hyz j hjl, ht i j hjl, mul_zero, sub_self]
  · rw [ha, mul_comm, sub_self]


variable [LinearOrder (FinEmb K p)]

lemma det_norm (M : Matrix (FinEmb K p) (FinEmb K p) (cpInt p))
    (hM : Submodule.span (cpInt p) (Set.range M.col) = cols K p) :
    ‖(M.det : Cp p)‖ = ∏ v : FinEmb K p, ∏ w with w < v, sep v w := by
  let t (v : FinEmb K p) := Finset.univ.filter (· < v)
  choose b hb hz he using fun v => cols_attain v (t v)
  let T := Matrix.of fun i j => b j i
  have low i j (h : j < i) : b i j = 0 :=
    hz i j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  have hs : Submodule.span (cpInt p) (Set.range T.col) = cols K p :=
    triang _ b hb low (fun x hx i hi => cp_dvd ((cols_le hx i
      (fun j hj => hi _ (Finset.mem_filter.mp hj).2)).trans_eq (he i).symm))
  rw [← hM] at hs
  rw [le_antisymm (cp_le (det_dvd T M hs.ge)) (cp_le (det_dvd M T hs.le)),
    Matrix.det_of_isLowerTriangular T (fun i j h => low j i h)]
  change ‖algebraMap (cpInt p) (Cp p) _‖ = _
  rw [map_prod, norm_prod]
  exact Finset.prod_congr rfl fun i _ => he i


private lemma lower_sum {ι : Type} [Fintype ι] [LinearOrder ι] (f : ι → ι → ℝ)
    (hf : ∀ i j, f i j = f j i) (hz : ∀ i, f i i = 0) :
    ∑ i, ∑ j, f i j = 2 * ∑ i, ∑ j with j < i, f i j := by
  simp_rw [two_mul, Finset.sum_filter]
  conv => rhs; rhs; rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [hf j i]
  rcases lt_trichotomy j i with h|rfl|h
  · rw [ite_eq_left h, ite_eq_right h.not_gt, add_zero]
  · simp [hz]
  · rw [ite_eq_right h.not_gt, ite_eq_left h, zero_add]

lemma det_contacts (M : Matrix (FinEmb K p) (FinEmb K p) (cpInt p))
    (hM : Submodule.span (cpInt p) (Set.range M.col) = cols K p) :
    -log (‖(M.det : Cp p)‖ ^ 2) = ∑ v : FinEmb K p, localDiffAt v := by
  have ne (v w : FinEmb K p) (h : w ∈ Finset.univ.filter (· < v)) : sep v w ≠ 0 :=
    (sep_pos (Finset.mem_filter.mp h).2.ne').ne'
  simp only [localDiffAt, finsum_eq_sum_of_fintype]
  rw [lower_sum _ (fun i j => by rw [contact_eq, contact_eq, sep_symm]) contact_self,
      det_norm M hM, log_pow, log_prod (fun v _ => Finset.prod_ne_zero_iff.mpr (ne v))]
  simp [contact_eq, log_prod (ne _)]


end OAI.NumberTheory.ShaFiniteness.Ram
