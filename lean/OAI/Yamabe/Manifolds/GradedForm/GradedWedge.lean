module

public import OAI.Yamabe.Manifolds.Alternating.Mixed

namespace OAI

/-!
# Construction of the wedge
-/

public section

noncomputable section

set_option maxSynthPendingDepth 8
set_option synthInstance.maxSize 4096

namespace Yamabe.Manifolds.GradedForm

variable {E F G U V W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {m n : ℕ}

private lemma alt_succ (g : E → (Fin n → E) → W)
    (tail : ∀ x, ∃ f : E [⋀^Fin n]→ₗ[ℝ] W, ∀ v, f v = g x v)
    (add : ∀ x y v, g (x + y) v = g x v + g y v)
    (smul : ∀ (c : ℝ) x v, g (c • x) v = c • g x v)
    (zero : ∀ (x : E) (v : Fin n → E) (i : Fin n), i.val = 0 → v i = x → g x v = 0) :
    ∃ f : E [⋀^Fin (n+1)]→ₗ[ℝ] W, ∀ v, f v = g (v 0) (fun i => v i.succ) := by
  choose t ht using tail
  have h (x : E) (v : Fin n → E) (i : Fin n) (hi : v i = x) : t x v = 0 := by
    let j : Fin n := ⟨0, Nat.zero_lt_of_lt i.isLt⟩
    by_cases e : j = i
    · rw [ht]
      exact zero x v j rfl (e ▸ hi)
    · apply neg_eq_zero.mp
      rw [← (t x).map_swap v e, ht]
      exact zero x _ j rfl (by rw [Function.comp_apply, Equiv.swap_apply_left, hi])
  let L : E →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin n => E) W :=
    { toFun := fun x => (t x).toMultilinearMap
      map_add' := by
        intro x y; ext v; change t (x + y) v = t x v + t y v
        rw [ht, ht, ht, add]
      map_smul' := by
        intro c x; ext v; change t (c • x) v = c • t x v
        rw [ht, ht, smul] }
  refine ⟨⟨LinearMap.uncurryLeft L, ?_⟩, fun v => ht _ _⟩
  intro v i j hij ne
  change t (v 0) (fun k => v k.succ) = 0
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (ne rfl).elim
  · rename_i j; exact h _ _ j hij.symm
  · rename_i i; exact h _ _ i hij
  · rename_i i j
    exact (t _).map_eq_zero_of_eq (i := i) (j := j) _ hij (fun e => ne (e ▸ rfl))

section

variable (B : U →L[ℝ] V →L[ℝ] W)
  (a a' : GradedForm E U) (b b' : GradedForm E V) (c : ℝ) (v : Fin n → E)

private lemma raw_add_left :
    wedgeRaw B (a + a') b n v = wedgeRaw B a b n v + wedgeRaw B a' b n v := by
  induction n generalizing a a' b with
  | zero => simp [wedgeRaw]
  | succ n ih =>
    rw [wedgeRaw, contract_add_right, parity_add, ih, ih, add_add_add_comm]
    simp only [wedgeRaw]

private lemma raw_add_right :
    wedgeRaw B a (b + b') n v = wedgeRaw B a b n v + wedgeRaw B a b' n v := by
  induction n generalizing a b b' with
  | zero => simp [wedgeRaw]
  | succ n ih =>
    rw [wedgeRaw, contract_add_right, ih, ih, add_add_add_comm]
    simp only [wedgeRaw]

private lemma raw_smul_left :
    wedgeRaw B (c • a) b n v = c • wedgeRaw B a b n v := by
  induction n generalizing a b with
  | zero => simp [wedgeRaw]
  | succ n ih =>
    simp only [wedgeRaw, contract_smul_right, parity_smul, ih, smul_add]

private lemma raw_smul_right :
    wedgeRaw B a (c • b) n v = c • wedgeRaw B a b n v := by
  induction n generalizing a b with
  | zero => simp [wedgeRaw]
  | succ n ih =>
    simp only [wedgeRaw, contract_smul_right, ih, smul_add]

private lemma raw_zero_left : wedgeRaw B (0 : GradedForm E U) b n v = 0 := by
  simpa only [zero_smul] using raw_smul_left B 0 b 0 v

private lemma raw_zero_right : wedgeRaw B a (0 : GradedForm E V) n v = 0 := by
  simpa only [zero_smul] using raw_smul_right B a 0 0 v

private lemma raw_neg_left : wedgeRaw B (-a) b n v = -wedgeRaw B a b n v := by
  simpa only [neg_one_smul] using raw_smul_left B a b (-1) v

private lemma raw_step_zero (x : E) (i : Fin n) (hi : i.val = 0) (hv : v i = x) :
    wedgeRaw B (contract x a) b n v + wedgeRaw B (parity a) (contract x b) n v = 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    obtain rfl : i = 0 := Fin.ext hi
    simp only [wedgeRaw, hv, contract_contract, contract_parity, raw_zero_left, raw_zero_right,
      raw_neg_left, zero_add, add_zero, add_neg_cancel]

private lemma raw_alt : ∃ f : E [⋀^Fin n]→ₗ[ℝ] W, ∀ v, f v = wedgeRaw B a b n v := by
  induction n generalizing a b with
  | zero =>
    exact ⟨(Alternating.of0 (B (a 0 0) (b 0 0))).toAlternatingMap, fun v => by rw [wedgeRaw]; rfl⟩
  | succ n ih =>
    simp only [wedgeRaw]
    apply alt_succ (fun x w => wedgeRaw B (contract x a) b n w + wedgeRaw B (parity a) (contract x b) n w)
    · intro x
      obtain ⟨p, hp⟩ := ih (contract x a) b
      obtain ⟨q, hq⟩ := ih (parity a) (contract x b)
      exact ⟨p + q, fun v => congrArg₂ (· + ·) (hp v) (hq v)⟩
    · intros; rw [contract_add_left, contract_add_left, raw_add_left, raw_add_right, add_add_add_comm]
    · intros; rw [contract_smul_left, contract_smul_left, raw_smul_left, raw_smul_right, smul_add]
    · intro x w
      exact raw_step_zero B a b w x

private lemma raw_norm {P Q : ℝ}
    (ha : ∀ i ≤ n, ‖a i‖ ≤ P) (hb : ∀ i ≤ n, ‖b i‖ ≤ Q) :
    ‖wedgeRaw B a b n v‖ ≤ 2^n * ‖B‖ * P * Q * ∏ i, ‖v i‖ := by
  induction n generalizing a b P Q with
  | zero =>
    rw [wedgeRaw, pow_zero, one_mul, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
      Alternating.apply_eq_to0 (a 0), Alternating.apply_eq_to0 (b 0)]
    refine (B.le_opNorm₂ ..).trans ?_
    rw [Alternating.norm_to0, Alternating.norm_to0]
    gcongr
    · exact mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (ha 0 le_rfl))
    · exact ha 0 le_rfl
    · exact hb 0 le_rfl
  | succ n ih =>
    rw [wedgeRaw, pow_succ, Fin.prod_univ_succ]
    refine (norm_add_le ..).trans ((add_le_add
      (ih (P := P * ‖v 0‖) (Q := Q) _ _ _ ?_ ?_)
      (ih (P := P) (Q := Q * ‖v 0‖) _ _ _ ?_ ?_)).trans ?_)
    · intro i h
      rw [contract_apply]
      exact (Alternating.norm_contract_le ..).trans (by gcongr; exact ha _ (Nat.succ_le_succ h))
    · intro i h; exact hb i (Nat.le_succ_of_le h)
    · intro i h
      simpa [parity_apply, norm_smul] using ha i (Nat.le_succ_of_le h)
    · intro i h
      rw [contract_apply]
      exact (Alternating.norm_contract_le ..).trans (by gcongr; exact hb _ (Nat.succ_le_succ h))
    · exact le_of_eq (by ring)

private lemma exists_bound (a : GradedForm E U) (n : ℕ) : ∃ P, ∀ i ≤ n, ‖a i‖ ≤ P :=
  ⟨∑ i ∈ Finset.range (n+1), ‖a i‖, fun _ hi =>
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))⟩

lemma wedge_eval : wedge B a b n v = wedgeRaw B a b n v := by
  obtain ⟨P, ha⟩ := exists_bound a n
  obtain ⟨Q, hb⟩ := exists_bound b n
  obtain ⟨f, hf⟩ := raw_alt (n := n) B a b
  refine _wedgeSpec B a b ⟨f.mkContinuous (2^n * ‖B‖ * P * Q) ?_, hf⟩ v
  intro w
  rw [hf]
  exact raw_norm _ _ _ _ ha hb

lemma norm_wedge_le {P Q : ℝ}
    (ha : ∀ i ≤ n, ‖a i‖ ≤ P) (hb : ∀ i ≤ n, ‖b i‖ ≤ Q) :
    ‖wedge B a b n‖ ≤ 2^n * ‖B‖ * P * Q := by
  have hP := (norm_nonneg _).trans (ha n le_rfl)
  have hQ := (norm_nonneg _).trans (hb n le_rfl)
  apply ContinuousAlternatingMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [wedge_eval]
  exact raw_norm _ _ _ _ ha hb

@[simp] lemma wedge_zero_eval (v : Fin 0 → E) :
    wedge B a b 0 v = B (a 0 v) (b 0 v) := by
  obtain rfl : v = 0 := Subsingleton.elim ..
  rw [wedge_eval, wedgeRaw]

@[simp] lemma wedge_zero : Alternating.to0 (wedge B a b 0) = B (Alternating.to0 (a 0)) (Alternating.to0 (b 0)) :=
  wedge_zero_eval B a b _

end

lemma contract_wedge (x : E) (B : U →L[ℝ] V →L[ℝ] W) (a : GradedForm E U) (b : GradedForm E V) :
    contract x (wedge B a b) = wedge B (contract x a) b + wedge B (parity a) (contract x b) := by
  funext n
  ext v
  rw [contract_eval, Pi.add_apply, ContinuousAlternatingMap.add_apply]
  simp only [wedge_eval, wedgeRaw, Fin.cons_zero, Fin.cons_succ]

/-! ### Linearity -/

@[simp] lemma wedge_add_left (B : U →L[ℝ] V →L[ℝ] W) (a a' : GradedForm E U) (b : GradedForm E V) :
    wedge B (a + a') b = wedge B a b + wedge B a' b := by
  funext n; ext v
  rw [Pi.add_apply, ContinuousAlternatingMap.add_apply, wedge_eval, wedge_eval, wedge_eval]
  exact raw_add_left ..

@[simp] lemma wedge_smul_left (B : U →L[ℝ] V →L[ℝ] W) (c : ℝ) (a : GradedForm E U) (b : GradedForm E V) :
    wedge B (c • a) b = c • wedge B a b := by
  funext n; ext v
  rw [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, wedge_eval, wedge_eval]
  exact raw_smul_left B a b c v

@[simp] lemma wedge_zero_left (B : U →L[ℝ] V →L[ℝ] W) (b : GradedForm E V) :
    wedge B (0 : GradedForm E U) b = 0 := by
  simpa only [zero_smul] using wedge_smul_left B 0 0 b

@[simp] lemma wedge_neg_left (B : U →L[ℝ] V →L[ℝ] W) (a : GradedForm E U) (b : GradedForm E V) :
    wedge B (-a) b = -wedge B a b := by
  simpa only [neg_one_smul] using wedge_smul_left B (-1) a b

@[simp] lemma wedge_sub_left (B : U →L[ℝ] V →L[ℝ] W) (a a' : GradedForm E U) (b : GradedForm E V) :
    wedge B (a - a') b = wedge B a b - wedge B a' b := by simp [sub_eq_add_neg]

@[simp] lemma wedge_add_right (B : U →L[ℝ] V →L[ℝ] W) (a : GradedForm E U) (b b' : GradedForm E V) :
    wedge B a (b + b') = wedge B a b + wedge B a b' := by
  funext n; ext v
  rw [Pi.add_apply, ContinuousAlternatingMap.add_apply, wedge_eval, wedge_eval, wedge_eval]
  exact raw_add_right ..

@[simp] lemma wedge_smul_right (B : U →L[ℝ] V →L[ℝ] W) (a : GradedForm E U) (c : ℝ) (b : GradedForm E V) :
    wedge B a (c • b) = c • wedge B a b := by
  funext n; ext v
  rw [Pi.smul_apply, ContinuousAlternatingMap.smul_apply, wedge_eval, wedge_eval]
  exact raw_smul_right B a b c v

@[simp] lemma wedge_zero_right (B : U →L[ℝ] V →L[ℝ] W) (a : GradedForm E U) :
    wedge B a (0 : GradedForm E V) = 0 := by
  simpa only [zero_smul] using wedge_smul_right B a 0 0

@[simp] lemma wedge_neg_right (B : U →L[ℝ] V →L[ℝ] W) (a : GradedForm E U) (b : GradedForm E V) :
    wedge B a (-b) = -wedge B a b := by
  simpa only [neg_one_smul] using wedge_smul_right B a (-1) b

@[simp] lemma wedge_sub_right (B : U →L[ℝ] V →L[ℝ] W) (a : GradedForm E U) (b b' : GradedForm E V) :
    wedge B a (b - b') = wedge B a b - wedge B a b' := by simp [sub_eq_add_neg]

@[simp] lemma wedge_add_coeff (B B' : U →L[ℝ] V →L[ℝ] W) (a : GradedForm E U) (b : GradedForm E V) :
    wedge (B + B') a b = wedge B a b + wedge B' a b := by
  funext n
  induction n generalizing a b with
  | zero => ext v; simp
  | succ n ih =>
    apply step
    intro x
    simp only [contract_wedge, contract_add_right, Pi.add_apply, ih]
    exact add_add_add_comm ..

@[simp] lemma wedge_smul_coeff (c : ℝ) (B : U →L[ℝ] V →L[ℝ] W) (a : GradedForm E U) (b : GradedForm E V) :
    wedge (c • B) a b = c • wedge B a b := by
  funext n
  induction n generalizing a b with
  | zero => ext v; simp
  | succ n ih =>
    apply step
    intro x
    simp only [contract_wedge, contract_smul_right, Pi.add_apply, Pi.smul_apply, ih, smul_add]

@[simp] lemma wedge_zero_coeff (a : GradedForm E U) (b : GradedForm E V) :
    wedge (0 : U →L[ℝ] V →L[ℝ] W) a b = 0 := by
  simpa only [zero_smul] using wedge_smul_coeff (W := W) 0 0 a b

@[simp] lemma wedge_neg_coeff (B : U →L[ℝ] V →L[ℝ] W) (a : GradedForm E U) (b : GradedForm E V) :
    wedge (-B) a b = -wedge B a b := by
  simpa only [neg_one_smul] using wedge_smul_coeff (-1) B a b

@[simp] lemma wedge_sub_coeff (B B' : U →L[ℝ] V →L[ℝ] W) (a : GradedForm E U) (b : GradedForm E V) :
    wedge (B - B') a b = wedge B a b - wedge B' a b := by simp [sub_eq_add_neg]

end Yamabe.Manifolds.GradedForm

end

end

end OAI
