module

public import OAI.NumberTheory.Langlands.MerUnits.Order
public import OAI.NumberTheory.Langlands.MerUnits.Gamma
public import OAI.NumberTheory.Langlands.Conjugate

/-!
# Algebra of entire and quotient order at most one
-/

public section

open Complex

namespace OAI.NumberTheory.Langlands.MerUnits

variable {f g : MerUnits}

lemma EntireOrderOne.analyticAt (hf : f.EntireOrderOne) (z : ℂ) : AnalyticAt ℂ f z :=
  (ord_nonneg_iff ..).mp (hf.ord_nonneg z)

lemma EntireOrderOne.differentiable (hf : f.EntireOrderOne) : Differentiable ℂ f :=
  fun z ↦ (hf.analyticAt z).differentiableAt

private lemma le_exp (x : ℝ) : x ≤ Real.exp x :=
  (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)

lemma entireOrderOne_const (c : ℂˣ) : (const c).EntireOrderOne where
  ord_nonneg z := by simp
  growth a ha := by
    refine ⟨‖(c:ℂ)‖, norm_pos_iff.mpr c.ne_zero, fun z ↦ ?_⟩
    rw [const_apply]
    have : 1 ≤ (1 + ‖z‖)^a := Real.one_le_rpow (by simp) (by linarith)
    exact (le_mul_of_one_le_right (norm_nonneg _) this).trans (le_exp _)

lemma entireOrderOne_one : (1:MerUnits).EntireOrderOne :=
  map_one (const) ▸ entireOrderOne_const 1

lemma EntireOrderOne.mul (hf : f.EntireOrderOne) (hg : g.EntireOrderOne) :
    (f*g).EntireOrderOne where
  ord_nonneg z := by rw [ord_mul]; exact add_nonneg (hf.ord_nonneg z) (hg.ord_nonneg z)
  growth a ha := by
    obtain ⟨C, hC, h⟩ := hf.growth a ha
    obtain ⟨D, hD, h'⟩ := hg.growth a ha
    refine ⟨C + D, by positivity, fun z ↦ ?_⟩
    rw [add_mul, Real.exp_add, mul_apply (hf.ord_nonneg z) (hg.ord_nonneg z), norm_mul]
    exact mul_le_mul (h z) (h' z) (norm_nonneg _) (Real.exp_pos _).le

lemma EntireOrderOne.quotOrderOne (hf : f.EntireOrderOne) : f.QuotOrderOne :=
  ⟨_, _, hf, entireOrderOne_one, by simp⟩

lemma quotOrderOne_const (c : ℂˣ) : (const c).QuotOrderOne :=
  (entireOrderOne_const c).quotOrderOne

lemma quotOrderOne_one : (1:MerUnits).QuotOrderOne :=
  entireOrderOne_one.quotOrderOne

lemma QuotOrderOne.mul (hf : f.QuotOrderOne) (hg : g.QuotOrderOne) :
    (f*g).QuotOrderOne := by
  obtain ⟨_, _, h₁, h₂, rfl⟩ := hf
  obtain ⟨_, _, h₃, h₄, rfl⟩ := hg
  exact ⟨_, _, h₁.mul h₃, h₂.mul h₄, div_mul_div_comm ..⟩

lemma QuotOrderOne.inv (hf : f.QuotOrderOne) : f⁻¹.QuotOrderOne := by
  obtain ⟨_, _, h₁, h₂, rfl⟩ := hf
  exact ⟨_, _, h₂, h₁, inv_div ..⟩

lemma QuotOrderOne.div (hf : f.QuotOrderOne) (hg : g.QuotOrderOne) :
    (f/g).QuotOrderOne :=
  (div_eq_mul_inv f g).symm ▸ hf.mul hg.inv

lemma EntireOrderOne.pow (hf : f.EntireOrderOne) (n : ℕ) : (f ^ n).EntireOrderOne := by
  induction n with
  | zero => rw [pow_zero]; exact entireOrderOne_one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

lemma entireOrderOne_multiset_prod {s : Multiset MerUnits}
    (h : ∀ f ∈ s, EntireOrderOne f) : s.prod.EntireOrderOne := by
  induction s using Multiset.induction_on with
  | empty => rw [Multiset.prod_zero]; exact entireOrderOne_one
  | cons f s ih =>
    rw [Multiset.prod_cons]
    exact (h _ (by simp)).mul (ih fun g hg ↦ h g (by simp [hg]))

lemma entireOrderOne_prod {ι : Type*} {s : Finset ι} {f : ι → MerUnits}
    (h : ∀ i ∈ s, (f i).EntireOrderOne) : (∏ i ∈ s, f i).EntireOrderOne :=
  entireOrderOne_multiset_prod (fun _ hk ↦ by
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hk
    exact h i hi)

lemma QuotOrderOne.pow (hf : f.QuotOrderOne) (n : ℕ) : (f ^ n).QuotOrderOne := by
  induction n with
  | zero => rw [pow_zero]; exact quotOrderOne_one
  | succ n ih => rw [pow_succ]; exact ih.mul hf

lemma quotOrderOne_multiset_prod {s : Multiset MerUnits}
    (h : ∀ f ∈ s, QuotOrderOne f) : s.prod.QuotOrderOne := by
  induction s using Multiset.induction_on with
  | empty => rw [Multiset.prod_zero]; exact quotOrderOne_one
  | cons f s ih =>
    rw [Multiset.prod_cons]
    exact (h _ (by simp)).mul (ih fun g hg ↦ h g (by simp [hg]))

lemma quotOrderOne_prod {ι : Type*} {s : Finset ι} {f : ι → MerUnits}
    (h : ∀ i ∈ s, (f i).QuotOrderOne) : (∏ i ∈ s, f i).QuotOrderOne :=
  quotOrderOne_multiset_prod (fun _ hk ↦ by
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.mp hk
    exact h i hi)

lemma QuotOrderOne.zpow (hf : f.QuotOrderOne) (n : ℤ) : (f ^ n).QuotOrderOne := by
  cases n with
  | ofNat n => exact hf.pow n
  | negSucc n => exact (hf.pow _).inv

lemma entireOrderOne_X : X.EntireOrderOne where
  ord_nonneg z := by rw [ord_X]; split <;> simp
  growth a ha := by
    refine ⟨1, one_pos, fun z ↦ ?_⟩
    rw [one_mul, X_apply]
    exact (le_add_of_nonneg_left zero_le_one).trans
      ((Real.self_le_rpow_of_one_le (by simp) ha.le).trans (le_exp _))

lemma entireOrderOne_expLinear (w : ℂ) : (expLinear w).EntireOrderOne where
  ord_nonneg z := by simp
  growth a ha := by
    refine ⟨1 + ‖w‖, by positivity, fun z ↦ ?_⟩
    rw [expLinear_apply, norm_exp, Real.exp_le_exp]
    refine (re_le_norm _).trans ?_
    rw [norm_mul]
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one)
      ((le_add_of_nonneg_left zero_le_one).trans (Real.self_le_rpow_of_one_le (by simp) ha.le))
      (norm_nonneg _) (by positivity)

lemma EntireOrderOne.affine (hf : f.EntireOrderOne) (u : ℂˣ) (b : ℂ) :
    (f.affine u b).EntireOrderOne where
  ord_nonneg z := by rw [ord_affine]; exact hf.ord_nonneg _
  growth a ha := by
    obtain ⟨C, hC, h⟩ := hf.growth a ha
    refine ⟨C * (1 + ‖(u:ℂ)‖ + ‖b‖)^a, by positivity, fun z ↦ ?_⟩
    rw [affine_apply, mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
    apply (h _).trans
    rw [Real.exp_le_exp]
    apply mul_le_mul_of_nonneg_left _ hC.le
    apply Real.rpow_le_rpow (by positivity) _ (by linarith)
    have := norm_add_le ((u:ℂ)*z) b
    rw [norm_mul] at this
    nlinarith [norm_nonneg (u:ℂ), norm_nonneg b, norm_nonneg z]

lemma EntireOrderOne.translate (hf : f.EntireOrderOne) (b : ℂ) :
    (f.translate b).EntireOrderOne := by
  rw [show f.translate b = f.affine 1 b by ext; simp]
  exact hf.affine _ _

lemma EntireOrderOne.reflect (hf : f.EntireOrderOne) (b : ℂ) :
    (f.reflect b).EntireOrderOne := by
  rw [show f.reflect b = f.affine (-1) b by ext; simp [sub_eq_add_neg, add_comm]]
  exact hf.affine _ _

lemma EntireOrderOne.conjugate (hf : f.EntireOrderOne) :
    f.conjugate.EntireOrderOne where
  ord_nonneg z := by rw [ord_conjugate]; exact hf.ord_nonneg _
  growth a ha := by
    obtain ⟨C, hC, h⟩ := hf.growth a ha
    exact ⟨C, hC, fun z ↦ by simpa using h (starRingEnd ℂ z)⟩

private lemma quotient_map (hf : f.QuotOrderOne) (F : MerUnits →* MerUnits)
    (hF : ∀ {g}, EntireOrderOne g → (F g).EntireOrderOne) : (F f).QuotOrderOne := by
  obtain ⟨_, _, h₁, h₂, rfl⟩ := hf
  exact ⟨_, _, hF h₁, hF h₂, map_div ..⟩

lemma QuotOrderOne.affine (hf : f.QuotOrderOne) (u : ℂˣ) (b : ℂ) :
    (f.affine u b).QuotOrderOne :=
  quotient_map hf _ (fun h ↦ h.affine u b)

lemma QuotOrderOne.translate (hf : f.QuotOrderOne) (b : ℂ) :
    (f.translate b).QuotOrderOne :=
  quotient_map hf _ (fun h ↦ h.translate b)

lemma QuotOrderOne.reflect (hf : f.QuotOrderOne) (b : ℂ) :
    (f.reflect b).QuotOrderOne :=
  quotient_map hf _ (fun h ↦ h.reflect b)

lemma QuotOrderOne.conjugate (hf : f.QuotOrderOne) : f.conjugate.QuotOrderOne :=
  quotient_map hf _ (fun h ↦ h.conjugate)

end OAI.NumberTheory.Langlands.MerUnits
