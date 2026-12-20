module
public import OAI.NumberTheory.RankCircuits.NSA.FMeasure
public import OAI.NumberTheory.RankCircuits.Cash.Field

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA.FMeasure

variable {I : Type*} (μ : FMeasure I)

/-- Mean-zero implies either all zero or some positive. -/
private theorem some_pos (x : I → ℝ) (e : μ.eval x = 0) :
    (∀ i ∈ μ.supp, x i = 0) ∨ (∃ i ∈ μ.supp, 0 < x i) := by
  by_cases h : ∃ i ∈ μ.supp, 0 < x i
  · exact .inr h
  push Not at h
  left
  intro i hi
  by_contra ne
  have : μ.eval x < μ.eval (fun _ => 0) :=
    μ.mono_on_strict h ⟨i,hi,lt_of_le_of_ne (h i hi) ne⟩
  rw [eval_zero,e] at this
  exact lt_irrefl _ this


/-- A chord crossing above the mean. -/
theorem chord (m : 0 < μ.mass) (x y : I → ℝ)
    (e : μ.eval x = 0) (d : μ.eval y = 0) :
    ∃ i ∈ μ.supp, ∃ j ∈ μ.supp, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      t * x i + (1-t)*x j = 0 ∧ 0 ≤ t * y i + (1-t)*y j := by
  rcases μ.some_pos x e with h|⟨k,hk,xk⟩
  · obtain ⟨i,hi,yi⟩ : ∃ i ∈ μ.supp, 0 ≤ y i := by
      rcases μ.some_pos y d with h0|⟨i,hi,p⟩
      · obtain ⟨i,hi⟩ := μ.supp_nonempty_iff.mpr m
        exact ⟨i,hi,(h0 _ hi).ge⟩
      · exact ⟨i,hi,p.le⟩
    exact ⟨i,hi,i,hi,1,zero_le_one,le_rfl,by simp [h i hi],by simpa⟩
  obtain ⟨i,hi,max⟩ := Finset.exists_max_image (μ.supp.filter (fun i => 0 < x i))
    (fun i => y i / x i) ⟨k, Finset.mem_filter.mpr ⟨hk,xk⟩⟩
  obtain ⟨hi,xi⟩ := Finset.mem_filter.mp hi
  let c := y i / x i
  have eq : y i = c * x i := by cash
  have z : μ.eval (fun j => y j - c * x j) = 0 := by rw [eval_sub, eval_mul,d,e]; ring
  obtain ⟨j,hj,xj,yj⟩ : ∃ j ∈ μ.supp, x j ≤ 0 ∧ c * x j ≤ y j := by
    rcases μ.some_pos _ z with h|⟨j,hj,p⟩
    · rcases μ.some_pos (fun i => -x i) (by rw [eval_neg,e,neg_zero]) with h0|⟨j,hj,p⟩
      · exfalso; cash [h0 i hi]
      · exact ⟨j,hj,by cash,by cash [h j hj]⟩
    · refine ⟨j,hj,?_,by cash⟩
      by_contra! bad
      have h : y j / x j ≤ c := max j (Finset.mem_filter.mpr ⟨hj,bad⟩)
      cash -zeta
  let t := -x j / (x i - x j)
  have t0 : 0 ≤ t := by cash
  have t1 : t ≤ 1 := by cash
  have cross : t * x i + (1-t)*x j = 0 := by cash
  exact ⟨i,hi,j,hj,t,t0,t1,cross,by cash -zeta⟩

private theorem pair_unit (m : 0 < μ.mass) (f g : I → ℝ) (u : μ.eval f = 1) :
    ∃ i ∈ μ.supp, ∃ j ∈ μ.supp, ∃ a b : ℝ,
      0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ μ.mass ∧
      1 = a * f i + b * f j ∧ μ.eval g = a * g i + b * g j := by
  obtain ⟨i,hi,j,hj,t,t0,t1,cross,high⟩ := μ.chord m
    (fun i => g i - μ.eval g * f i) (fun i => f i - μ.mass⁻¹)
    (by rw [eval_sub,eval_mul,u]; ring)
    (by rw [eval_sub,eval_const,u]; cash)
  let d := t * f i + (1-t)*f j
  have h : μ.mass⁻¹ ≤ d := by cash
  have d0 : 0 < d := by cash -zeta
  have c : μ.eval g * d = t * g i + (1-t)*g j := by cash
  exact ⟨i,hi,j,hj,t/d,(1-t)/d,by cash -zeta,by cash -zeta,by cash -zeta,
    by cash,by cash -zeta⟩


private theorem pair_nonzero (f g : I → ℝ) (h : μ.eval f ≠ 0) :
    ∃ i ∈ μ.supp, ∃ j ∈ μ.supp, ∃ a b : ℝ,
      0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ μ.mass ∧
      μ.eval f = a * f i + b * f j ∧ μ.eval g = a * g i + b * g j := by
  have m : 0 < μ.mass := by
    apply μ.supp_nonempty_iff.mp
    by_contra bad
    rw [μ.eval_eq f, Finset.not_nonempty_iff_eq_empty.mp bad, Finset.sum_empty] at h
    exact h rfl
  obtain ⟨i,hi,j,hj,a,b,u,v,s,e,d⟩ := μ.pair_unit m
    (fun i => (μ.eval f)⁻¹ * f i) g (by rw [eval_mul]; cash)
  exact ⟨i,hi,j,hj,a,b,u,v,s,by cash [a*f i + b*f j],d⟩

/-- Conical two-point lemma with weight bound. -/
theorem cone_pair (f g : I → ℝ) :
    (μ.eval f = 0 ∧ μ.eval g = 0) ∨
    ∃ i ∈ μ.supp, ∃ j ∈ μ.supp, ∃ a b : ℝ,
      0 ≤ a ∧ 0 ≤ b ∧ a+b ≤ μ.mass ∧
      μ.eval f = a * f i + b * f j ∧ μ.eval g = a * g i + b * g j := by
  by_cases h : μ.eval f = 0
  · by_cases j : μ.eval g = 0
    · exact .inl ⟨h,j⟩
    · right; simpa only [and_comm] using μ.pair_nonzero g f j
  · exact .inr (μ.pair_nonzero f g h)

end OAI.NumberTheory.RankCircuits.NSA.FMeasure
