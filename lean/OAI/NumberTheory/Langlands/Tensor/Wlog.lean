module

public import OAI.NumberTheory.Langlands.Tensor.Soft

/-! # Arithmetic in log-price coordinates -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

variable {a b : WithBot ℝ} {x y : ℝ}

@[simp] theorem wexp_bot : wexp ⊥ = 0 := rfl
@[simp] theorem wexp_coe (x : ℝ) : wexp x = Real.exp x := rfl
@[simp] theorem wexp_zero : wexp 0 = 1 := Real.exp_zero

theorem strictMono_wexp : StrictMono wexp := by
  intro a b h
  cases b
  · exact (not_lt_bot h).elim
  cases a
  · exact Real.exp_pos _
  exact Real.exp_lt_exp.mpr (WithBot.coe_lt_coe.mp h)

@[simp] theorem wexp_le_wexp : wexp a ≤ wexp b ↔ a ≤ b :=
  strictMono_wexp.le_iff_le
@[simp] theorem wexp_lt_wexp : wexp a < wexp b ↔ a < b :=
  strictMono_wexp.lt_iff_lt
@[simp] theorem wexp_inj : wexp a = wexp b ↔ a = b :=
  strictMono_wexp.injective.eq_iff

@[simp] theorem wexp_nonneg (a) : 0 ≤ wexp a := (@wexp_le_wexp ⊥ a).mpr bot_le
@[simp] theorem wexp_eq_zero : wexp a = 0 ↔ a = ⊥ := @wexp_inj a ⊥
@[simp] theorem wexp_pos : 0 < wexp a ↔ a ≠ ⊥ := (@wexp_lt_wexp ⊥ a).trans bot_lt_iff_ne_bot

theorem wexp_add (a b) : wexp (a+b) = wexp a * wexp b := by
  cases a <;> cases b <;> simp [← WithBot.coe_add, Real.exp_add]

theorem wlog_pos_arg (h : 0 < x) : wlog x = Real.log x := ite_eq_left h

@[simp] theorem wlog_eq_bot : wlog x = ⊥ ↔ x ≤ 0 := by
  simp [wlog, ite_eq_right_iff]

@[simp] theorem wlog_zero : wlog 0 = ⊥ := wlog_eq_bot.mpr le_rfl

@[simp] theorem wlog_one : wlog 1 = 0 := by simp [wlog]

@[simp] theorem wlog_exp (x : ℝ) : wlog (Real.exp x) = x := by
  rw [wlog_pos_arg (Real.exp_pos _), Real.log_exp]

@[simp] theorem wlog_wexp (a) : wlog (wexp a) = a := by cases a <;> simp

theorem wexp_wlog_max (x : ℝ) : wexp (wlog x) = max x 0 := by
  rcases le_or_gt x 0 with h | h
  · rw [wlog_eq_bot.mpr h, wexp_bot, max_eq_right h]
  · rw [wlog_pos_arg h, wexp_coe, Real.exp_log h, max_eq_left h.le]

theorem wexp_wlog (h : 0 ≤ x) : wexp (wlog x) = x :=
  (wexp_wlog_max x).trans (max_eq_left h)

theorem wlog_le_iff : wlog x ≤ a ↔ x ≤ wexp a := by
  rw [← wexp_le_wexp, wexp_wlog_max, max_le_iff, and_iff_left (wexp_nonneg _)]

theorem monotone_wlog : Monotone wlog :=
  (show GaloisConnection wlog wexp from fun _ _ => wlog_le_iff).monotone_l

theorem wlog_mul (hx : 0 ≤ x) (hy : 0 ≤ y) : wlog (x*y) = wlog x + wlog y := by
  rw [← wexp_inj, wexp_add, wexp_wlog (mul_nonneg hx hy), wexp_wlog hx, wexp_wlog hy]

theorem wexp_sum {ι : Type*} (s : Finset ι) (f : ι → WithBot ℝ) :
    wexp (∑ i ∈ s, f i) = ∏ i ∈ s, wexp (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ h ih => rw [Finset.sum_insert h, Finset.prod_insert h, wexp_add, ih]

theorem wlog_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, 0 ≤ f i) :
    wlog (∏ i ∈ s, f i) = ∑ i ∈ s, wlog (f i) := by
  rw [← wexp_inj, wexp_wlog (Finset.prod_nonneg h), wexp_sum]
  exact Finset.prod_congr rfl fun i hi => (wexp_wlog (h i hi)).symm

theorem range_wexp : Set.range wexp = Set.Ici 0 := by
  ext y
  exact ⟨by rintro ⟨a,rfl⟩; exact wexp_nonneg _, fun h => ⟨_, wexp_wlog h⟩⟩

theorem embedding_wexp : Topology.IsEmbedding wexp :=
  strictMono_wexp.isEmbedding_of_ordConnected (by rw [range_wexp]; exact Set.ordConnected_Ici)

@[fun_prop] theorem continuous_wexp : Continuous wexp := embedding_wexp.continuous

@[fun_prop] theorem continuous_wlog : Continuous wlog := by
  rw [embedding_wexp.continuous_iff]
  simp only [Function.comp_def, wexp_wlog_max]
  fun_prop

instance : ContinuousAdd (WithBot ℝ) where
  continuous_add := by
    rw [embedding_wexp.continuous_iff]
    simp only [Function.comp_def, wexp_add]
    fun_prop

end OAI.NumberTheory.Langlands.Tensor
