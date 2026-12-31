module

public import OAI.NumberTheory.Langlands.Tensor.Sparse

/-! # Diagonals and the direct sum rule -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

variable {X K α β : Type} [Field K] [Finite α] [Finite β]

theorem Test.mk_branches (s : Finset X) (hs : s.Nonempty)
    {A : Format X α} (hA : A.On s) (t : β → α → K) :
    Test.mk ((Format.diag s hs).prod A) (fun i => t i.1 i.2) =
      Test.mk (Format.direct s hs (fun _ : β => A) (fun _ => hA))
        (fun i => t i.1 i.2) := by
  let e : β × α ≃ (Σ _ : β, α) :=
    ⟨fun i => ⟨i.1,i.2⟩, fun i => (i.1,i.2), fun _ => rfl, fun _ => rfl⟩
  refine mk_equiv e ?_ (fun _ => rfl)
  rintro x ⟨i,a⟩ ⟨j,b⟩
  let D := Format.direct s hs (fun _ : β => A) (fun _ => hA)
  change D.eqAt x ⟨i,a⟩ ⟨j,b⟩ ↔ (x ∈ s → i = j) ∧ A.eqAt x a b
  by_cases hx : x ∈ s
  · rcases eq_or_ne i j with rfl | ne
    · simp [D]
    constructor
    · intro h
      exact (ne (Format.direct_eqAt_tag _ _ _ _ _ _ _ hx h)).elim
    · exact fun h => (ne (h.1 hx)).elim
  · exact iff_of_true (Format.on_direct _ _ _ _ hx _ _)
      ⟨fun h => (hx h).elim,hA hx a b⟩

namespace Price

variable {p : Price X K} {τ : Tariff K}

@[simp] theorem width_empty (p : Price X K) (τ) : p.width τ ∅ = 0 := by simp [width]

theorem gap_def [DecidableEq X] (p : Price X K) (τ) (x y) :
    p.gap τ x y = p.width τ {x, y} := by
  unfold gap
  congr
  exact Subsingleton.elim _ _

theorem gap_comm (p : Price X K) (τ) (x y) : p.gap τ x y = p.gap τ y x := by
  classical
  rw [gap_def, gap_def, Finset.pair_comm]

namespace WeakLaw

variable (hp : p.WeakLaw τ)

include hp

theorem branches (s : Finset X) (hs : s.Nonempty)
    {A : Format X α} (hA : A.On s) (t : β → α → K) :
    p.eval ((Format.diag s hs).prod A) (fun i => t i.1 i.2) =
      soft (p.width τ s + τ.side) (fun i => p.eval A (t i)) := by
  rw [eval, Test.mk_branches s hs hA t]
  exact hp.direct s hs _ _ t

theorem diag (s : Finset X) (hs : s.Nonempty) (t : α → K) :
    p.eval (.diag s hs) t =
      soft (p.width τ s + τ.side) (fun i => τ.charge (t i)) := by
  simp_rw [← hp.scalar]
  rw [← hp.branches s hs (fun _ _ _ _ => trivial)]
  exact p.eval_equiv (Equiv.prodPUnit α).symm
    (fun _ _ _ => and_iff_left trivial) (fun _ => rfl)

theorem param_nonneg (s) : 0 ≤ p.width τ s + τ.side := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using τ.side_nonneg
  have e : (0 : WithBot ℝ) ≤ p.eval (.diag s hs) (fun _ : Bool => 1) :=
    τ.charge_one.ge.trans (hp.entry_le _ (fun _ => 1) false)
  rw [width, dite_eq_left hs, sub_add_cancel]
  apply div_nonneg _ (Real.log_pos (by norm_num)).le
  generalize p.eval (.diag s hs) (fun _ : Bool => 1) = a at *
  cases a
  · exact le_rfl
  · exact WithBot.coe_le_coe.mp e

theorem sum_param_nonneg (s) : 0 ≤ p.width τ s + (s.card + 1) * τ.side :=
  (hp.param_nonneg s).trans (add_le_add_right
    (le_mul_of_one_le_left τ.side_nonneg (by simp)) _)

theorem diag_one (s : Finset X) (hs : s.Nonempty) (α : Type) [Finite α] [Nonempty α] :
    p.eval (.diag s hs) (fun _ : α => 1) =
      ↑((p.width τ s + τ.side) * Real.log (Nat.card α)) := by
  rw [hp.diag, soft_const (hp.param_nonneg s), τ.charge_one, zero_add]

theorem diag_one_le (s : Finset X) (hs : s.Nonempty) (α : Type) [Finite α] :
    p.eval (.diag s hs) (fun _ : α => 1) ≤
      ↑((p.width τ s + τ.side) * Real.log (Nat.card α)) := by
  cases isEmpty_or_nonempty α
  · rw [hp.diag, soft_empty]; exact bot_le
  exact (hp.diag_one ..).le

theorem diag_bit (s : Finset X) (hs : s.Nonempty) :
    p.eval (.diag s hs) (fun _ : Bool => 1) =
      ↑((p.width τ s + τ.side) * Real.log 2) := by
  simpa [Nat.card_eq_fintype_card] using hp.diag_one s hs Bool

theorem width_singleton (x : X) : p.width τ {x} = 0 := by
  have h := hp.diag_bit {x} (Finset.singleton_nonempty _)
  rw [← Format.single, hp.single, τ.vec_eq, soft_const τ.side_nonneg,
    τ.charge_one, zero_add, WithBot.coe_eq_coe] at h
  have e : τ.side * Real.log 2 = (p.width τ {x} + τ.side) * Real.log 2 := by
    simpa [Nat.card_eq_fintype_card] using h
  have := mul_right_cancel₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne' e
  linarith

theorem gap_self (x : X) : p.gap τ x x = 0 := by
  classical
  simp [gap_def,hp.width_singleton]

end WeakLaw

theorem Law.gap_nonneg (hp : p.Law τ) (x y) : 0 ≤ p.gap τ x y :=
  hp.width_nonneg _

end Price
end OAI.NumberTheory.Langlands.Tensor
