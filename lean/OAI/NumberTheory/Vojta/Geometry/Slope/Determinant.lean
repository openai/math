module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import OAI.NumberTheory.Vojta.Geometry.Slope.AdelicMetric
import OAI.NumberTheory.Transcendence.Arith.Gauge.Det

/-!
# Determinant inequalities
-/

@[expose] public section

noncomputable section

open Module MeasureTheory

namespace OAI.NumberTheory.Vojta.Geometry

variable {K : Type} [Field K] {E : Type} [AddCommGroup E] [Module K E]
variable {F : Type} [AddCommGroup F] [Module K F]
variable {ι κ : Type} {v : AbsoluteValue K ℝ}

namespace UltrametricSeminorm

lemma nonarch (p : UltrametricSeminorm v E) : IsNonarchimedean p := p.add_le

lemma neg (p : UltrametricSeminorm v E) (x : E) : p (-x) = p x := by
  rw [← neg_one_smul K x, p.smul, AbsoluteValue.map_neg, map_one, one_mul]

lemma sub_le (p : UltrametricSeminorm v E) (x y : E) : p (x - y) ≤ max (p x) (p y) := by
  simpa only [sub_eq_add_neg, p.neg] using p.add_le x (-y)

lemma sum_le (p : UltrametricSeminorm v E) {s : Finset ι} {x : ι → E} {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ i ∈ s, p (x i) ≤ r) : p (∑ i ∈ s, x i) ≤ r := by
  rcases s.eq_empty_or_nonempty with hs|hs
  · simpa [hs] using hr
  · exact (p.nonarch.apply_sum_le_sup hs).trans (Finset.sup'_le _ _ h)

lemma comp_apply (p : UltrametricSeminorm v E) (f : F →ₗ[K] E) (y) : p.comp f y = p (f y) := rfl

variable [Fintype ι]

lemma det_def [d : DecidableEq ι] (p : UltrametricSeminorm v E) (x : ι → E) :
    p.det x = ⨅ b : Basis ι K E, v (b.det x) * ∏ i, p (b i) := by
  have h : d = Classical.typeDecidableEq ι := Subsingleton.elim ..
  subst_vars
  rfl

lemma det_nonneg (p : UltrametricSeminorm v E) (x : ι → E) : 0 ≤ p.det x := by
  classical
  exact Real.iInf_nonneg fun _ => mul_nonneg (v.nonneg _) (Finset.prod_nonneg fun _ _ => p.nonneg _)

lemma det_le [DecidableEq ι] (p : UltrametricSeminorm v E) (x : ι → E) (b : Basis ι K E) :
    p.det x ≤ v (b.det x) * ∏ i, p (b i) := by
  rw [det_def]
  refine ciInf_le ?_ b
  refine ⟨0, ?_⟩
  rintro r ⟨b, rfl⟩
  exact mul_nonneg (v.nonneg _) (Finset.prod_nonneg fun _ _ => p.nonneg _)

lemma det_basis_le (p : UltrametricSeminorm v E) (b : Basis ι K E) :
    p.det b ≤ ∏ i, p (b i) := by
  classical
  simpa only [Basis.det_self, map_one, one_mul] using p.det_le b b

lemma det_eq [DecidableEq ι] (p : UltrametricSeminorm v E) (x : ι → E) (b : Basis ι K E) :
    p.det x = v (b.det x) * p.det b := by
  rw [det_def, det_def, Real.mul_iInf_of_nonneg (v.nonneg _)]
  refine iInf_congr fun c => ?_
  have h : c.det x = c.det b * b.det x :=
    DFunLike.congr_fun (AlternatingMap.eq_smul_basis_det b c.det) x
  rw [h, map_mul, mul_comm (v (c.det b)), mul_assoc]

lemma det_le_prod (p : UltrametricSeminorm v E) (x : ι → E) :
    p.det x ≤ ∏ i, p (x i) := by
  classical
  have h : 0 ≤ ∏ i, p (x i) := Finset.prod_nonneg fun _ _ => p.nonneg _
  cases isEmpty_or_nonempty (Basis ι K E)
  · simpa [det_def] using h
  let b : Basis ι K E := Classical.ofNonempty
  by_cases hx : b.det x = 0
  · rw [p.det_eq x b, hx, map_zero, zero_mul]; exact h
  obtain ⟨li, sp⟩ := b.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr hx)
  simpa using p.det_basis_le (Basis.mk li sp.ge)

lemma det_reindex [Fintype κ] (p : UltrametricSeminorm v E) (x : κ → E) (e : ι ≃ κ) :
    p.det (x ∘ e) = p.det x := by
  classical
  let r : Basis ι K E ≃ Basis κ K E := {
    toFun := (·.reindex e)
    invFun := (·.reindex e.symm)
    left_inv b := by ext; simp
    right_inv b := by ext; simp }
  rw [det_def, det_def, ← r.iInf_comp]
  refine iInf_congr fun b => ?_
  simp only [r, Equiv.coe_fn_mk, Basis.det_reindex, Basis.reindex_apply]
  rw [e.symm.prod_comp (fun i => p (b i))]

lemma det_comp_equiv (p : UltrametricSeminorm v F) (e : E ≃ₗ[K] F) (x : ι → E) :
    (p.comp e.toLinearMap).det x = p.det (e ∘ x) := by
  classical
  let r : Basis ι K E ≃ Basis ι K F := {
    toFun := (·.map e)
    invFun := (·.map e.symm)
    left_inv b := by ext; simp
    right_inv b := by ext; simp }
  rw [det_def, det_def, ← r.iInf_comp]
  refine iInf_congr fun b => ?_
  simp [r, Basis.det_map, Function.comp_def, comp_apply]

lemma det_mono {p q : UltrametricSeminorm v E} (h : ∀ x, p x ≤ q x) (x : ι → E) :
    p.det x ≤ q.det x := by
  classical
  cases isEmpty_or_nonempty (Basis ι K E)
  · simp [det_def]
  conv_rhs => rw [det_def]
  exact le_ciInf fun b => (p.det_le x b).trans
    (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (fun _ _ => p.nonneg _) (fun _ _ => h _)) (v.nonneg _))

lemma det_bound_matrix [DecidableEq ι] (hv : IsNonarchimedean v)
    (a : Matrix ι ι K) (r c : ι → ℝ) (h : ∀ i j, v (a i j) ≤ r i * c j) :
    v a.det ≤ (∏ i, r i) * ∏ j, c j := by
  rw [Matrix.det_apply']
  refine (hv.apply_sum_le_sup Finset.univ_nonempty).trans ?_
  refine Finset.sup'_le _ _ fun σ _ => ?_
  have h1 : v (↑(↑(Equiv.Perm.sign σ) : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
  rw [map_mul, h1, one_mul, map_prod, ← Equiv.prod_comp σ r, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) (fun _ _ => h ..)

lemma det_bound [DecidableEq ι] (p : UltrametricSeminorm v E) (hv : IsNonarchimedean v)
    (f : ι → Module.Dual K E) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (h : ∀ i x, v (f i x) ≤ r i * p x)
    (b : Basis ι K E) :
    v (Matrix.det (.of fun i j => f i (b j))) ≤ (∏ i, r i) * p.det b := by
  let : Nonempty (Basis ι K E) := ⟨b⟩
  rw [det_def, Real.mul_iInf_of_nonneg (Finset.prod_nonneg fun i _ => hr i)]
  refine le_ciInf fun c => ?_
  let A := Matrix.of (fun i j => f i (c j))
  have he : Matrix.of (fun i j => f i (b j)) = A * c.toMatrix b := by
    ext i j
    simp only [Matrix.mul_apply, A, Matrix.of_apply, Basis.toMatrix_apply]
    simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using
      congrArg (f i) (c.sum_repr (b j)).symm
  rw [he, Matrix.det_mul, map_mul, ← Basis.det_apply, mul_comm (v A.det), mul_left_comm]
  exact mul_le_mul_of_nonneg_left (det_bound_matrix hv A r _ (fun i j => h i (c j))) (v.nonneg _)

lemma det_lower (p : UltrametricSeminorm v E) (hv : IsNonarchimedean v)
    (b : Basis ι K E) (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (h : ∀ i x, v (b.repr x i) ≤ r i * p x) :
    1 ≤ (∏ i, r i) * p.det b := by
  classical
  have hm : Matrix.of (fun i j => b.coord i (b j)) = (1 : Matrix ι ι K) := by
    ext i j
    simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]
  simpa only [hm, Matrix.det_one, map_one] using p.det_bound hv b.coord r hr h b

lemma Nondegenerate.exists_pos {p : UltrametricSeminorm v E} (hp : p.Nondegenerate) (f : Module.Dual K E) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, v (f x) ≤ C * p x := by
  obtain ⟨C, h⟩ := hp f
  exact ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right ..),
    fun x => (h x).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (p.nonneg x))⟩

lemma Nondegenerate.det_pos {p : UltrametricSeminorm v E} (hp : p.Nondegenerate) (hv : IsNonarchimedean v)
    (b : Basis ι K E) : 0 < p.det b := by
  choose r hr h using fun i => hp.exists_pos (b.coord i)
  exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one
    (p.det_lower hv b r (fun i => (hr i).le) h)) (Finset.prod_nonneg fun _ _ => (hr _).le)

lemma Nondegenerate.pos {p : UltrametricSeminorm v E} (hp : p.Nondegenerate) {x : E} (hx : x ≠ 0) : 0 < p x := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero K hx
  obtain ⟨C, hC, hf'⟩ := hp.exists_pos f
  exact pos_of_mul_pos_right ((v.pos hf).trans_le (hf' x)) hC.le

lemma Nondegenerate.comp {p : UltrametricSeminorm v E} (hp : p.Nondegenerate) (f : F →ₗ[K] E) (hf : Function.Injective f) :
    (p.comp f).Nondegenerate := by
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  intro l
  obtain ⟨C, h⟩ := hp (l.comp g)
  refine ⟨C, fun x => ?_⟩
  have hl : g (f x) = x := DFunLike.congr_fun hg x
  simpa [hl, comp_apply] using h (f x)

lemma nd_of_lower (p : UltrametricSeminorm v E) (b : Basis ι K E)
    (h : ∀ i, ∃ C : ℝ, ∀ x, v (b.repr x i) ≤ C * p x) : p.Nondegenerate := by
  choose C hC using h
  intro f
  refine ⟨∑ i, v (f (b i)) * C i, fun x => ?_⟩
  conv_lhs => rw [← b.sum_repr x, map_sum]
  rw [Finset.sum_mul]
  apply (v.sum_le ..).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [map_smul, smul_eq_mul, map_mul, mul_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC i x) (v.nonneg _)

lemma coord_det_le [DecidableEq ι] (p : UltrametricSeminorm v E) (b : Basis ι K E) (x : E) (i : ι) :
    v (b.repr x i) * p.det b ≤ p x * ∏ j ∈ Finset.univ \ {i}, p (b j) := by
  rw [← OAI.NumberTheory.Transcendence.Arith.Gauge.det_update, ← p.det_eq]
  refine (p.det_le_prod _).trans_eq ?_
  rw [← Finset.prod_update_of_mem (Finset.mem_univ i) (fun j => p (b j)) (p x)]
  exact Finset.prod_congr rfl fun j _ => by by_cases h : j = i <;> simp [h]

lemma nd_of_det_pos (p : UltrametricSeminorm v E) (b : Basis ι K E) (h : 0 < p.det b) : p.Nondegenerate := by
  classical
  refine p.nd_of_lower b fun i => ⟨(∏ j ∈ Finset.univ \ {i}, p (b j)) / p.det b,
    fun x => ?_⟩
  rw [mul_comm, ← mul_div_assoc]
  exact (le_div_iff₀ h).mpr (p.coord_det_le b x i)

lemma det_eq_prod (p : UltrametricSeminorm v E) (hv : IsNonarchimedean v)
    (b : Basis ι K E) (h : ∀ x i, v (b.repr x i) * p (b i) ≤ p x) :
    p.det b = ∏ i, p (b i) := by
  refine le_antisymm (p.det_basis_le b) ?_
  rcases (Finset.prod_nonneg (s := Finset.univ) (fun i _ => p.nonneg (b i))).eq_or_lt with he|he
  · rw [← he]; exact p.det_nonneg _
  have hp i : 0 < p (b i) := lt_of_le_of_ne (p.nonneg _) (Ne.symm
    (Finset.prod_ne_zero_iff.mp he.ne' i (Finset.mem_univ _)))
  have h' := p.det_lower hv b (fun i => (p (b i))⁻¹)
    (fun i => inv_nonneg.mpr (hp i).le) (fun i x =>
    (le_inv_mul_iff₀' (hp i)).mpr (h x i))
  rw [Finset.prod_inv_distrib] at h'
  simpa using (le_inv_mul_iff₀ he).mp h'

end UltrametricSeminorm
end OAI.NumberTheory.Vojta.Geometry
