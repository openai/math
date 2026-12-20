module
public import OAI.NumberTheory.RankCircuits.Marker.Plane
public import OAI.NumberTheory.RankCircuits.Marker.Dilation

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

open Matrix

variable {I : Obj} [HIdx I]

private theorem quadratic (t : ℝˢ) (ht : 0 ≤ t) :
    ∃ z : ℝˢ, 0 ≤ z ∧ z ≤ t ∧
      t = hexp z - hexp (-z) := by
  standardize with ht
  let r := Real.sqrt (t^2+4)
  let l := (t+r)/2
  have hsq : r^2 = _ := Real.sq_sqrt (by positivity)
  have two : 2 ≤ r := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by nlinarith)
  have one : 1 ≤ l := by unfold l; linarith
  have pos : 0 < l := by linarith
  have eqn : t = l - l⁻¹ := by
    field_simp
    unfold l
    nlinarith
  refine ⟨Real.log l, Real.log_nonneg one, (Real.log_le_sub_one_of_pos pos).trans ?_, ?_⟩
  · linarith [inv_le_one_of_one_le₀ one]
  · rw [Real.exp_neg, Real.exp_log pos]; exact eqn

/-- Two-coordinate balanced parameter vector. -/
@[internal] def duolog (i j : I) (r : ℝˢ) : I ⟶ᵢ ℝˢ :=
  hsingle i r - hsingle j r

variable {i j : I}

theorem duolog_i (ne : i ≠ j) (r : ℝˢ) : duolog i j r i = r := by
  standardize with ne; simp [ne]
theorem duolog_j (ne : i ≠ j) (r : ℝˢ) : duolog i j r j = -r := by
  standardize with ne; simp [Ne.symm ne]
theorem duolog_rest {k : I} (ki : k ≠ i) (kj : k ≠ j) (r : ℝˢ) :
    duolog i j r k = 0 := by standardize with ki kj; simp [ki,kj]

theorem duolog_total (i j : I) (r : ℝˢ) : htotal (duolog i j r) = 0 := by
  standardize; simp [Finset.sum_sub_distrib,Pi.single_apply]

private theorem legs (l : ℝˢ) : ∃ c : ℝˢ, c^2 + (l*c)^2 = 1 := by
  standardize
  refine ⟨(Real.sqrt (1+l^2))⁻¹, ?_⟩
  rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
  field_simp

theorem slider_factors (ne : i ≠ j) (t : ℝˢ) (ht : 0 ≤ t) :
    ∃ r : ℝˢ, 0 ≤ r ∧ r ≤ 2*t ∧
      ∃ u v : HGL I ℝ, Turn u ∧ Turn v ∧
        slider i j t = u * dil (duolog i j r) * v := by
  obtain ⟨z,hz,zt,rfl⟩ := quadratic t ht
  obtain ⟨c,h⟩ := legs (hexp z)
  have h' : (hexp z*c)^2 + c^2 = 1 := by rw [add_comm,h]
  refine ⟨2*z, by linarith, by linarith,
    _, _, plane_turn ne h', (plane_turn ne h).inv, ?_⟩
  rw [eq_mul_inv_iff_mul_eq]
  apply hm_injective
  rw [hm_mul,hm_mul]
  apply ext_hmvec
  intro x
  rw [hmvec_mul,hmvec_mul]
  have inv : hexp z * hexp (-z) = 1 := by standardize; rw [← Real.exp_add]; simp
  have e : 2*z/2 = z := by ring
  apply arr_ext
  intro k
  by_cases ki : k = i
  · rw [ki,slider_i ne, plane_i ne h, plane_j ne h, plane_i ne h',
      dil_mulVec,dil_mulVec,duolog_i ne,duolog_j ne,neg_div,e]
    linear_combination -c*(x i)*inv
  rw [slider_k ne _ ki]
  by_cases kj : k = j
  · rw [kj, plane_j ne h, plane_j ne h',
      dil_mulVec,dil_mulVec,duolog_i ne,duolog_j ne,neg_div,e]
    linear_combination -c*(x j)*inv
  have z0 : hexp 0 = 1 := by standardize; exact Real.exp_zero
  rw [plane_k ne h _ ki kj, plane_k ne h' _ ki kj,
    dil_mulVec,duolog_rest ki kj,zero_div,z0,one_mul]

end OAI.NumberTheory.RankCircuits.NSA
