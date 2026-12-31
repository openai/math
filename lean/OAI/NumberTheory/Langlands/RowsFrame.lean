module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Congr
public import OAI.ArithmeticGeometry.Langlands.WordFrame
public import OAI.LinearAlgebra.Langlands.PrimitiveVec.Prim

/-!
# Frame inputs from rows

Primitive vectors, translated frames with bounded precision cost, and
stability of frame hypotheses under coarse perturbation.
-/

public section

namespace OAI.NumberTheory.Langlands

open LinearAlgebra.Langlands

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

open ArithmeticGeometry.Langlands.Word

theorem primitiveVec_red {ι : Type} [Fintype ι] {x : ι → K} (hx : ‖x‖ = 1) (n : ℕ) :
    PrimitiveVec (redVec n x) := by
  classical
  have hi : ∃ i, ‖x i‖ = 1 := by
    by_contra! h
    have hh : ‖x‖ < 1 := by
      rw [pi_norm_lt_iff zero_lt_one]
      exact fun i => lt_of_le_of_ne ((norm_le_pi_norm _ _).trans hx.le) (h i)
    exact hh.ne hx
  obtain ⟨i, hi⟩ := hi
  let y : ι → K := Pi.single i (x i)⁻¹
  have hy : ‖y‖ = 1 := by simp [y, Pi.norm_single, hi]
  have he : x ⬝ᵥ y = 1 := by
    have hn : x i ≠ 0 := norm_pos_iff.mp (by rw [hi]; exact zero_lt_one)
    simp [y, hn]
  refine ⟨redVec n y, ?_⟩
  rw [← ((redVec_self hx.le).dot (redVec_self hy.le)).eq, he, red_one]

namespace WeightMonodromy.Rows

open ArithmeticGeometry.Langlands

variable {G : Type} [Group G] [TopologicalSpace G] (R : Rows G K)

theorem primitive_row (n : ℕ) (g : G) : PrimitiveVec (redVec n (R.row g)) :=
  primitiveVec_red (R.norm_row g) n

theorem primitive_col (n : ℕ) (g : G) : PrimitiveVec (redVec n (R.col g)) :=
  primitiveVec_red (R.norm_col g) n

theorem Congr.row_dist {R : Rows G K} {k : ℕ} {g h} (hgh : R.Congr k g h) :
    dist (R.row g) (R.row h) ≤ (((resChar K).val : ℝ) ^ k)⁻¹ := by
  rw [dist_eq_norm_sub]
  exact congr_iff.mp hgh

theorem Congr.col_dist {R : Rows G K} {k : ℕ} {g h} (hgh : R.Congr k g h) :
    dist (R.col g) (R.col h) ≤ (((resChar K).val : ℝ) ^ k)⁻¹ := by
  rw [dist_eq_norm_sub]
  exact ((R.col_red g).eq_iff (R.col_red h)).mp hgh.col

/-- Any left translate of the row frame is a cost-zero basis. -/
theorem row_frame_left (g : G) (k : ℕ) :
    ApproxBasis (fun i => R.row (g * R.frame i)) k := by
  classical
  refine ApproxBasis.mono (k := 0) ⟨fun i => R.norm_row_le _, fun i => ?_⟩ (k.zero_le)
  refine ⟨dotAdj (R.act g⁻¹) (Pi.basisFun K _ i), ?_, fun j => ?_⟩
  · refine (norm_dotAdj_le _ (fun x => (R.norm_act _ x).le) _).trans ?_
    rw [norm_basisFun, pow_zero]
  · rw [dot_dotAdj, R.act_row, inv_mul_cancel_left, R.row_frame]
    simp [Pi.basisFun_apply, Pi.single_apply, eq_comm]

/-- A row can be included anywhere. -/
theorem row_include (x : G) (i : R.ι) (k : ℕ) :
    ∃ f : R.ι → G, f i = x ∧ ApproxBasis (R.row ∘ f) k :=
  ⟨fun j => x * (R.frame i)⁻¹ * R.frame j, inv_mul_cancel_right x _,
    R.row_frame_left _ _⟩

/-- A column basis tolerates arbitrary left translation with the same cost. -/
theorem col_translate {f : R.ι → G} {k} (h : ApproxBasis (R.col ∘ f) k) (g : G) :
    ApproxBasis (fun i => R.col (g * f i)) k := by
  refine ⟨fun i => R.norm_col_le _, fun i => ?_⟩
  obtain ⟨v, hv, hi⟩ := h.dual i
  refine ⟨R.act g v, by rwa [R.norm_act], fun j => ?_⟩
  rw [← dotAdj_dot, R.dotAdj_act_col, inv_mul_cancel_left]
  exact hi j

theorem col_frame_basis : ∃ k, ApproxBasis (fun i => R.col (R.frame i)⁻¹) k := by
  apply ApproxBasis.of_linearIndependent (fun i => R.norm_col_le _)
  simp_rw [R.col_frame_inv]
  exact R.colBasis.linearIndependent

theorem col_include : ∃ k, ∀ (x : G) (i : R.ι),
    ∃ f : R.ι → G, f i = x ∧ ApproxBasis (R.col ∘ f) k := by
  obtain ⟨k, hk⟩ := R.col_frame_basis
  refine ⟨k, fun x i => ⟨fun j => x * R.frame i * (R.frame j)⁻¹, mul_inv_cancel_right x _, ?_⟩⟩
  exact R.col_translate (f := fun j => (R.frame j)⁻¹) hk _

end WeightMonodromy.Rows
end OAI.NumberTheory.Langlands
