module

public import OAI.NumberTheory.Langlands.Tensor.Tariff.Vec
import OAI.NumberTheory.Langlands.Tensor.Tariff.Euclidean

/-! # Characterizing operator charge -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Tariff

variable {K : Type} [Field K] (τ : Tariff K) {α β : Type}

theorem opNorm_nonneg (M : Matrix β α K) : 0 ≤ τ.opNorm M := by
  cases τ with
  | finite v =>
    exact Real.iSup_nonneg (fun _ => Real.iSup_nonneg (fun _ => v.nonneg _))
  | infinite =>
    exact Real.iSup_nonneg (fun _ => div_nonneg (euclidean_nonneg _) (euclidean_nonneg _))

@[simp] theorem size_op (M : Matrix β α K) : τ.size (τ.op M) = τ.opNorm M :=
  mass_credit τ.scale_ne (τ.opNorm_nonneg _)

variable [Finite α] [Finite β]

private def out (M : Matrix β α K) (t : α → K) (i : β) := ∑ᶠ j, M i j * t j

/-- Rough (Frobenius) bound. -/
private theorem out_le (M : Matrix β α K) (t) :
    τ.vec (out M t) ≤ τ.vec (fun p : β × α => M p.1 p.2) + τ.vec t := by
  rw [τ.vec_eq, τ.vec_slices, ← soft_add]
  exact soft_mono (fun i => τ.charge_dot (M i) t)

private theorem entry_le_of_bound {M : Matrix β α K} {a}
    (h : ∀ t, τ.vec (out M t) ≤ a + τ.vec t)
    (i j) : τ.charge (M i j) ≤ a := by
  classical
  let := Fintype.ofFinite α
  let t := fun k => if k = j then (1 : K) else 0
  have b := (τ.charge_le_vec (out M t) i).trans (h t)
  rw [τ.vec_single j t (fun k hk => ite_eq_right hk)] at b
  simpa [out, t, finsum_eq_sum_of_fintype] using b

theorem op_nonarch (h : τ.side = 0) (M : Matrix β α K) :
    τ.op M = τ.vec (fun p : β × α => M p.1 p.2) := by
  cases τ with
  | infinite => exact False.elim ((half_pos ‹_›).ne' h)
  | finite v hv c hc =>
    unfold op vec
    suffices (⨆ i, ⨆ j, v (M i j)) = ⨆ p : β × α, v (M p.1 p.2) from
      congrArg (fun a => (↑c : WithBot ℝ) * wlog a) this
    have h1 : 0 ≤ ⨆ p : β × α, v (M p.1 p.2) := Real.iSup_nonneg (fun _ => v.nonneg _)
    apply le_antisymm
    · refine Real.iSup_le (fun i => Real.iSup_le (fun j => ?_) h1) h1
      exact le_ciSup (Set.finite_range (fun p : β × α => v (M p.1 p.2))).bddAbove (i,j)
    · refine Real.iSup_le ?_ (Real.iSup_nonneg (fun _ => Real.iSup_nonneg (fun _ => v.nonneg _)))
      rintro ⟨i,j⟩
      exact (le_ciSup (Set.finite_range (fun j => v (M i j))).bddAbove j).trans
        (le_ciSup (Set.finite_range (fun i => ⨆ j, v (M i j))).bddAbove i)

section Arch

variable (σ : K →+* ℂ) (c : ℝ) (hc : 0 < c)

local notation "T" => (Tariff.infinite σ c hc)

private def ratio (σ : K →+* ℂ) (M : Matrix β α K) (t : α → ℂ) :=
  euclidean (fun i => ∑ᶠ j, σ (M i j) * t j) / euclidean t

private theorem ratio_iff (M : Matrix β α K) (a) :
    (∀ t, ratio σ M t ≤ (T).size a) ↔
      ∀ t, (T).vec (out M t) ≤ a + (T).vec t := by
  have key (t : α → K) :
      (T).vec (out M t) ≤ a + (T).vec t ↔
      euclidean (fun i => ∑ᶠ j, σ (M i j) * σ (t j)) ≤ (T).size a * euclidean (σ ∘ t) := by
    rw [vec_le_iff, size_add, size_vec]
    have h : σ ∘ out M t = fun i => ∑ᶠ j, σ (M i j) * σ (t j) := by
      let := Fintype.ofFinite α
      ext i
      simp [out, finsum_eq_sum_of_fintype, map_sum]
    rw [← h]; rfl
  constructor
  · intro h t
    by_cases ht : t = 0
    · subst t
      have : out M 0 = 0 := by ext; simp [out]
      rw [this, vec_zero]
      exact bot_le
    have hp : 0 < (T).size ((T).vec t) := by
      rw [← (T).size_bot, (T).strictMono_size.lt_iff_lt, bot_lt_iff_ne_bot, Ne, (T).vec_eq_bot]
      exact ht
    rw [size_vec] at hp
    exact (key t).mpr ((div_le_iff₀ hp).mp (h (σ ∘ t)))
  · intro h t
    have b := euclidean_test σ M _ ((T).size_nonneg a) (fun t => (key t).mp (h t)) t
    unfold ratio
    rcases (euclidean_nonneg t).eq_or_lt with e | hp
    · rw [← e, div_zero]
      exact (T).size_nonneg a
    exact (div_le_iff₀ hp).mpr b

private theorem arch (M : Matrix β α K) (a) :
    (T).op M ≤ a ↔ ∀ t, (T).vec (out M t) ≤ a + (T).vec t := by
  rw [← ratio_iff, ← (T).strictMono_size.le_iff_le, size_op]
  apply ciSup_le_iff
  have h := (ratio_iff σ c hc M _).mpr (out_le T M)
  exact ⟨_, Set.forall_mem_range.mpr h⟩

end Arch

/-- The operator charge tests precisely the vector inequality over the
given field; in the infinite-place case real embeddings this uses
orthogonality on complexification. -/
theorem op_le_iff {M : Matrix β α K} {a} :
    τ.op M ≤ a ↔
      ∀ t, τ.vec (fun i => ∑ᶠ j, M i j * t j) ≤ a + τ.vec t := by
  by_cases h : τ.side = 0
  · rw [op_nonarch τ h]
    constructor
    · intro ha t
      exact (out_le τ M t).trans (add_le_add_left ha _)
    · intro hb
      rw [vec_le_nonarch τ h]
      exact fun _ => entry_le_of_bound τ hb _ _
  cases τ
  · exact (h rfl).elim
  exact arch ..

theorem vec_action (M : Matrix β α K) (t) :
    τ.vec (fun i => ∑ᶠ j, M i j * t j) ≤ τ.op M + τ.vec t :=
  τ.op_le_iff.mp le_rfl t

theorem entry_le_op (M : Matrix β α K) (i j) :
    τ.charge (M i j) ≤ τ.op M :=
  entry_le_of_bound τ (τ.vec_action M) i j

theorem op_le_vec (M : Matrix β α K) :
    τ.op M ≤ τ.vec (fun p : β × α => M p.1 p.2) :=
  τ.op_le_iff.mpr (out_le τ M)

@[simp] theorem op_eq_bot {M : Matrix β α K} : τ.op M = ⊥ ↔ M = 0 := by
  constructor
  · intro h
    ext i j
    exact τ.charge_eq_bot.mp (le_bot_iff.mp ((τ.entry_le_op M i j).trans h.le))
  · rintro rfl
    exact le_bot_iff.mp ((τ.op_le_vec _).trans_eq τ.vec_zero)

theorem op_trivial {M : Matrix β α K} (h : M ≠ 0) : trivial.op M = 0 := by
  rw [op_nonarch trivial rfl]
  apply vec_trivial
  intro e
  exact h (Matrix.ext fun i j => congrFun e (i,j))

theorem op_trivial_le (M : Matrix β α K) : trivial.op M ≤ 0 := by
  by_cases h : M = 0
  · rw [op_eq_bot _ |>.mpr h]; exact bot_le
  exact (op_trivial h).le

end OAI.NumberTheory.Langlands.Tensor.Tariff
