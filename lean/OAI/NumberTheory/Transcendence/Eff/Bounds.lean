module

public import OAI.NumberTheory.Transcendence.Eff.Finsets
public import Mathlib.Algebra.Order.Ring.WithTop
public import Mathlib.Data.Int.Interval
public import Mathlib.Order.Interval.Finset.Fin

/-!
# More operations for bounds

* `WithBot` and `WithTop`, represented as in `Option`.
* Finite suprema and infima.
* Finite intervals.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

/-! ## WithBot and WithTop -/

@[effect] theorem can_option_map₂ :
    Can (ALL (α : Type u) (β : Type v) (γ : Type w) [ERep α] [ERep β] [ERep γ],
      getE (@Option.map₂ α β γ)) := by
  unfold Option.map₂
  eff

instance repWithBot {α : Type u} [ERep α] : ERep (WithBot α) :=
  (inferInstance : ERep (Option α))

@[effect] theorem splitOn_withBot :
    Can (ALL (α : Type u) [ERep α], INPUT x : WithBot α, ALL A : ETask,
      eCase (ALL _ : x = ⊥, A) ⟶ₑ
      eCase (INPUT y : α, ALL _ : x = y, A) ⟶ₑ
      splitOnE x A) := splitOn_option

@[effect] theorem can_withBot_rec :
    Can (ALL (α : Type u) (β : WithBot α → Type v) [ERep α] [∀ x, ERep (β x)],
      getE (@WithBot.recBotCoe α β)) := by
  eff_intro' α β (b,h) (f,g) x
  eff_destruct! x with [] [y]
  · eff_apply h
  · eff_apply g y
    eff

@[effect] theorem can_withBot_bot :
    Can (ALL (α : Type u) [ERep α],
      getE (⊥ : WithBot α)) := can_none

@[effect] theorem can_withBot_some :
    Can (ALL (α : Type u) [ERep α],
      getE (@WithBot.some α)) := can_some

@[effect] theorem can_withBot_eq_bot :
    Can (ALL (α : Type u) [ERep α],
      getE (fun x : WithBot α => x = ⊥)) := can_option_eq_none

@[effect] theorem can_withBot_bot_eq :
    Can (ALL (α : Type u) [ERep α],
      getE (fun x : WithBot α => ⊥ = x)) := can_option_none_eq

@[effect] theorem can_withBot_map :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@WithBot.map α β)) := can_option_map

@[effect] theorem can_withBot_map₂ :
    Can (ALL (α : Type u) (β : Type v) (γ : Type w) [ERep α] [ERep β] [ERep γ],
      getE (@WithBot.map₂ α β γ)) := can_option_map₂

@[effect] theorem can_withBot_decEqE :
    Can (ALL (α : Type u) [ERep α],
      decEqE α ⟶ₑ decEqE (WithBot α)) := can_option_eq

@[effect] theorem can_withBot_semiEqE :
    Can (ALL (α : Type u) [ERep α],
      semiEqE α ⟶ₑ semiEqE (WithBot α)) := can_semi_eq_option

@[effect] theorem can_withBot_listAll :
    Can (ALL (α : Type u) [ERep α],
      listAll α ⟶ₑ listAll (WithBot α)) := can_listAll_option

@[effect] theorem can_withBot_enumerate :
    Can (ALL (α : Type u) [ERep α],
      enumerate α ⟶ₑ enumerate (WithBot α)) := can_enum_option

instance repWithTop {α : Type u} [ERep α] : ERep (WithTop α) :=
  (inferInstance : ERep (Option α))

@[effect] theorem splitOn_withTop :
    Can (ALL (α : Type u) [ERep α], INPUT x : WithTop α, ALL A : ETask,
      eCase (ALL _ : x = ⊤, A) ⟶ₑ
      eCase (INPUT y : α, ALL _ : x = y, A) ⟶ₑ
      splitOnE x A) := splitOn_option

@[effect] theorem can_withTop_rec :
    Can (ALL (α : Type u) (β : WithTop α → Type v) [ERep α] [∀ x, ERep (β x)],
      getE (@WithTop.recTopCoe α β)) := by
  eff_intro' α β (b,h) (f,g) x
  eff_destruct! x with [] [y]
  · eff_apply h
  · eff_apply g y
    eff

@[effect] theorem can_withTop_top :
    Can (ALL (α : Type u) [ERep α],
      getE (⊤ : WithTop α)) := can_none

@[effect] theorem can_withTop_some :
    Can (ALL (α : Type u) [ERep α],
      getE (@WithTop.some α)) := can_some

@[effect] theorem can_withTop_eq_top :
    Can (ALL (α : Type u) [ERep α],
      getE (fun x : WithTop α => x = ⊤)) := can_option_eq_none

@[effect] theorem can_withTop_top_eq :
    Can (ALL (α : Type u) [ERep α],
      getE (fun x : WithTop α => ⊤ = x)) := can_option_none_eq

@[effect] theorem can_withTop_map :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β],
      getE (@WithTop.map α β)) := can_option_map

@[effect] theorem can_withTop_map₂ :
    Can (ALL (α : Type u) (β : Type v) (γ : Type w) [ERep α] [ERep β] [ERep γ],
      getE (@WithTop.map₂ α β γ)) := can_option_map₂

@[effect] theorem can_withTop_decEqE :
    Can (ALL (α : Type u) [ERep α],
      decEqE α ⟶ₑ decEqE (WithTop α)) := can_option_eq

@[effect] theorem can_withTop_semiEqE :
    Can (ALL (α : Type u) [ERep α],
      semiEqE α ⟶ₑ semiEqE (WithTop α)) := can_semi_eq_option

@[effect] theorem can_withTop_listAll :
    Can (ALL (α : Type u) [ERep α],
      listAll α ⟶ₑ listAll (WithTop α)) := can_listAll_option

@[effect] theorem can_withTop_enumerate :
    Can (ALL (α : Type u) [ERep α],
      enumerate α ⟶ₑ enumerate (WithTop α)) := can_enum_option

@[effect] theorem can_withBot_unbot :
    Can (ALL (α : Type u) [ERep α],
      getE (@WithBot.unbot α)) := by
  eff_intro' α x h
  eff_destruct! x with [] [y]
  · eff_abort
    exact h rfl
  · eff_change getE y
    eff

@[effect] theorem can_withBot_unbotD :
    Can (ALL (α : Type u) [ERep α],
      getE (@WithBot.unbotD α)) := by
  eff_intro' α d x
  eff_destruct! x with [] [y]
  · rw [WithBot.unbotD_bot]
    eff
  · rw [WithBot.unbotD_coe]
    eff

@[effect] theorem can_withBot_top :
    Can (ALL (α : Type u) [ERep α] [Top α],
      getE (⊤ : α) ⟶ₑ getE (⊤ : WithBot α)) := by
  eff_intro' α
  rw [← WithBot.coe_top]
  eff

@[effect] theorem can_withBot_zero :
    Can (ALL (α : Type u) [ERep α] [Zero α],
      getE (0 : α) ⟶ₑ getE (0 : WithBot α)) := by
  eff_intro' α
  rw [← WithBot.coe_zero]
  eff

@[effect] theorem can_withBot_one :
    Can (ALL (α : Type u) [ERep α] [One α],
      getE (1 : α) ⟶ₑ getE (1 : WithBot α)) := by
  eff_intro' α
  rw [← WithBot.coe_one]
  eff

@[effect] theorem can_withBot_sup :
    Can (ALL (α : Type u) [ERep α] [SemilatticeSup α],
      getE (fun x y : α => x ⊔ y) ⟶ₑ getE (fun x y : WithBot α => x ⊔ y)) := by
  eff_intro' α x y
  eff_destruct! x with [] [a] <;> eff_destruct! y with [] [b]
  · rw [bot_sup_eq]
    eff
  · rw [bot_sup_eq]
    eff
  · rw [sup_bot_eq]
    eff
  · rw [← WithBot.coe_sup]
    eff

@[effect] theorem can_withBot_inf :
    Can (ALL (α : Type u) [ERep α] [SemilatticeInf α],
      getE (fun x y : α => x ⊓ y) ⟶ₑ getE (fun x y : WithBot α => x ⊓ y)) := by
  eff_intro' α x y
  eff_destruct! x with [] [a] <;> eff_destruct! y with [] [b]
  · rw [bot_inf_eq]
    eff
  · rw [bot_inf_eq]
    eff
  · rw [inf_bot_eq]
    eff
  · rw [← WithBot.coe_inf]
    eff

@[effect] theorem can_withBot_add :
    Can (ALL (α : Type u) [ERep α] [Add α],
      getE (fun x y : α => x + y) ⟶ₑ getE (fun x y : WithBot α => x + y)) := by
  eff_intro' α
  eff_change getE (WithBot.map₂ (fun x y : α => x + y))
  eff

@[effect] theorem can_withBot_mul :
    Can (ALL (α : Type u) [ERep α] [DecidableEq α] [MulZeroClass α],
      decEqE α ⟶ₑ getE (0 : α) ⟶ₑ getE (fun x y : α => x * y) ⟶ₑ
      getE (fun x y : WithBot α => x * y)) := by
  eff_intro' α x y
  rw [WithBot.mul_def]
  eff

@[effect] theorem can_withTop_untop :
    Can (ALL (α : Type u) [ERep α],
      getE (@WithTop.untop α)) := by
  eff_intro' α x h
  eff_destruct! x with [] [y]
  · eff_abort
    exact h rfl
  · eff_change getE y
    eff

@[effect] theorem can_withTop_untopD :
    Can (ALL (α : Type u) [ERep α],
      getE (@WithTop.untopD α)) := by
  eff_intro' α d x
  eff_destruct! x with [] [y]
  · rw [WithTop.untopD_top]
    eff
  · rw [WithTop.untopD_coe]
    eff

@[effect] theorem can_withTop_bot :
    Can (ALL (α : Type u) [ERep α] [Bot α],
      getE (⊥ : α) ⟶ₑ getE (⊥ : WithTop α)) := by
  eff_intro' α
  rw [← WithTop.coe_bot]
  eff

@[effect] theorem can_withTop_zero :
    Can (ALL (α : Type u) [ERep α] [Zero α],
      getE (0 : α) ⟶ₑ getE (0 : WithTop α)) := by
  eff_intro' α
  rw [← WithTop.coe_zero]
  eff

@[effect] theorem can_withTop_one :
    Can (ALL (α : Type u) [ERep α] [One α],
      getE (1 : α) ⟶ₑ getE (1 : WithTop α)) := by
  eff_intro' α
  rw [← WithTop.coe_one]
  eff

@[effect] theorem can_withTop_inf :
    Can (ALL (α : Type u) [ERep α] [SemilatticeInf α],
      getE (fun x y : α => x ⊓ y) ⟶ₑ getE (fun x y : WithTop α => x ⊓ y)) := by
  eff_intro' α x y
  eff_destruct! x with [] [a] <;> eff_destruct! y with [] [b]
  · rw [top_inf_eq]
    eff
  · rw [top_inf_eq]
    eff
  · rw [inf_top_eq]
    eff
  · rw [← WithTop.coe_inf]
    eff

@[effect] theorem can_withTop_sup :
    Can (ALL (α : Type u) [ERep α] [SemilatticeSup α],
      getE (fun x y : α => x ⊔ y) ⟶ₑ getE (fun x y : WithTop α => x ⊔ y)) := by
  eff_intro' α x y
  eff_destruct! x with [] [a] <;> eff_destruct! y with [] [b]
  · rw [top_sup_eq]
    eff
  · rw [top_sup_eq]
    eff
  · rw [sup_top_eq]
    eff
  · rw [← WithTop.coe_sup]
    eff

@[effect] theorem can_withTop_add :
    Can (ALL (α : Type u) [ERep α] [Add α],
      getE (fun x y : α => x + y) ⟶ₑ getE (fun x y : WithTop α => x + y)) := by
  eff_intro' α
  eff_change getE (WithTop.map₂ (fun x y : α => x + y))
  eff

@[effect] theorem can_withTop_mul :
    Can (ALL (α : Type u) [ERep α] [DecidableEq α] [MulZeroClass α],
      decEqE α ⟶ₑ getE (0 : α) ⟶ₑ getE (fun x y : α => x * y) ⟶ₑ
      getE (fun x y : WithTop α => x * y)) := by
  eff_intro' α x y
  rw [WithTop.mul_def]
  eff

@[effect] theorem can_withBot_le :
    Can (ALL (α : Type u) [ERep α] [LE α],
      decLeE α ⟶ₑ decLeE (WithBot α)) := by
  eff_intro' α x y
  eff_destruct! x with [] [a]
  · eff_true
    exact bot_le
  eff_destruct! y with [] [b]
  · eff_false
    exact WithBot.not_coe_le_bot a
  rw [WithBot.coe_le_coe]
  eff

@[effect] theorem can_withTop_le :
    Can (ALL (α : Type u) [ERep α] [LE α],
      decLeE α ⟶ₑ decLeE (WithTop α)) := by
  eff_intro' α x y
  eff_destruct! y with [] [b]
  · eff_true
    exact le_top
  eff_destruct! x with [] [a]
  · eff_false
    exact WithTop.not_top_le_coe b
  rw [WithTop.coe_le_coe]
  eff

@[effect] theorem can_withBot_lt :
    Can (ALL (α : Type u) [ERep α] [LT α],
      getE (fun x y : α => x < y) ⟶ₑ getE (fun x y : WithBot α => x < y)) := by
  eff_intro' α x y
  eff_destruct! y with [] [b]
  · eff_false
    exact WithBot.not_lt_bot x
  eff_destruct! x with [] [a]
  · eff_true
    exact WithBot.bot_lt_coe b
  rw [WithBot.coe_lt_coe]
  eff

@[effect] theorem can_withTop_lt :
    Can (ALL (α : Type u) [ERep α] [LT α],
      getE (fun x y : α => x < y) ⟶ₑ getE (fun x y : WithTop α => x < y)) := by
  eff_intro' α x y
  eff_destruct! x with [] [a]
  · eff_false
    exact WithTop.not_top_lt y
  eff_destruct! y with [] [b]
  · eff_true
    exact WithTop.coe_lt_top a
  rw [WithTop.coe_lt_coe]
  eff

/-! ## More finite suprema and infima -/

@[effect] theorem can_finset_sup' :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β] [SemilatticeSup α],
      getE (fun x y : α => x ⊔ y) ⟶ₑ getE (@Finset.sup' α β _)) := by
  unfold Finset.sup'
  eff

@[effect] theorem can_finset_inf' :
    Can (ALL (α : Type u) (β : Type v) [ERep α] [ERep β] [SemilatticeInf α],
      getE (fun x y : α => x ⊓ y) ⟶ₑ getE (@Finset.inf' α β _)) := by
  unfold Finset.inf'
  eff

@[effect] theorem can_finset_max :
    Can (ALL (α : Type u) [ERep α] [LinearOrder α],
      getE (fun x y : α => max x y) ⟶ₑ getE (@Finset.max α _)) := by
  unfold Finset.max
  eff

@[effect] theorem can_finset_max' :
    Can (ALL (α : Type u) [ERep α] [LinearOrder α],
      getE (fun x y : α => max x y) ⟶ₑ getE (@Finset.max' α _)) := by
  unfold Finset.max'
  eff

@[effect] theorem can_list_max? :
    Can (ALL (α : Type u) [ERep α] [Max α],
      getE (fun x y : α => max x y) ⟶ₑ getE (@List.max? α _)) := by
  eff_intro' α l
  eff_destruct! l with [] [x l] <;> rw [List.max?] <;> eff

@[effect] theorem can_list_max :
    Can (ALL (α : Type u) [ERep α] [Max α],
      getE (fun x y : α => max x y) ⟶ₑ getE (@List.max α _)) := by
  eff_intro' α l h
  eff_destruct! l with [] [x l]
  · eff_abort
    exact h rfl
  rw [List.max]
  eff

@[effect] theorem can_finset_min :
    Can (ALL (α : Type u) [ERep α] [LinearOrder α],
      getE (fun x y : α => min x y) ⟶ₑ getE (@Finset.min α _)) := by
  unfold Finset.min
  eff

@[effect] theorem can_finset_min' :
    Can (ALL (α : Type u) [ERep α] [LinearOrder α],
      getE (fun x y : α => min x y) ⟶ₑ getE (@Finset.min' α _)) := by
  unfold Finset.min'
  eff

@[effect] theorem can_list_min? :
    Can (ALL (α : Type u) [ERep α] [Min α],
      getE (fun x y : α => min x y) ⟶ₑ getE (@List.min? α _)) := by
  eff_intro' α l
  eff_destruct! l with [] [x l] <;> rw [List.min?] <;> eff

@[effect] theorem can_list_min :
    Can (ALL (α : Type u) [ERep α] [Min α],
      getE (fun x y : α => min x y) ⟶ₑ getE (@List.min α _)) := by
  eff_intro' α l h
  eff_destruct! l with [] [x l]
  · eff_abort
    exact h rfl
  rw [List.min]
  eff

/-! ## Finite intervals

Core operation: closed interval. We get other intervals by filtering.
Also a fallback in finite ambient types (with finData).
-/

@[effect] theorem can_nat_castEmbedding :
    Can (ALL (R : Type u) [ERep R] [AddMonoidWithOne R] [CharZero R],
      getE (Nat.cast (R := R)) ⟶ₑ getE (Nat.castEmbedding (R := R))) := by
  eff_intro' R +h
  eff_apply h

@[effect] theorem can_addLeftEmbedding :
    Can (ALL (G : Type u) [ERep G] [Add G] [IsLeftCancelAdd G],
      getE (fun x y : G => x + y) ⟶ₑ
      getE (@addLeftEmbedding G _ _)) := by
  eff_intro' G x y
  eff_change getE (x + y)
  eff

@[effect] theorem can_addRightEmbedding :
    Can (ALL (G : Type u) [ERep G] [Add G] [IsRightCancelAdd G],
      getE (fun x y : G => x + y) ⟶ₑ
      getE (@addRightEmbedding G _ _)) := by
  eff_intro' G x y
  eff_change getE (y + x)
  eff

@[effect] theorem can_mulLeftEmbedding :
    Can (ALL (G : Type u) [ERep G] [Mul G] [IsLeftCancelMul G],
      getE (fun x y : G => x * y) ⟶ₑ
      getE (@mulLeftEmbedding G _ _)) := by
  eff_intro' G x y
  eff_change getE (x * y)
  eff

@[effect] theorem can_mulRightEmbedding :
    Can (ALL (G : Type u) [ERep G] [Mul G] [IsRightCancelMul G],
      getE (fun x y : G => x * y) ⟶ₑ
      getE (@mulRightEmbedding G _ _)) := by
  eff_intro' G x y
  eff_change getE (y * x)
  eff

@[effect] theorem eff_nat_Icc : Eff (@Finset.Icc ℕ _ _) := by
  eff_intro a b
  rw [Nat.Icc_eq_range']
  eff

@[effect] theorem eff_nat_Iic : Eff (@Finset.Iic ℕ _ _) := by
  eff_intro a
  rw [Finset.Iic_eq_Icc, Nat.bot_eq_zero]
  eff

@[effect] theorem eff_int_Icc : Eff (@Finset.Icc ℤ _ _) := by
  eff_intro a b
  rw [Int.Icc_eq_finset_map]
  eff

theorem can_finset_subset :
    Can (ALL (α : Type u) [ERep α] (s t : Finset α) (_ : s ⊆ t),
      getE t ⟶ₑ
      (INPUT x, ALL _ : x ∈ t, getE (x ∈ s)) ⟶ₑ
      getE s) := by
  classical
  eff_intro' α s t h +_ +mem
  eff_via t.filter (· ∈ s)
  · eff_apply can_finset_filter_on
    · eff
    · eff_apply mem
  · ext x
    exact Finset.mem_filter.trans ⟨And.right, fun hx => ⟨h hx, hx⟩⟩

theorem can_finset_of_mem :
    Can (ALL (α : Type u) [ERep α] (s : Finset α),
      finData α ⟶ₑ getE (fun x => x ∈ s) ⟶ₑ getE s) := by
  eff_intro' α s
  eff_obtain t ht := can_finset_all α
  · eff
  eff_apply can_finset_subset α s t (fun x _ => ht x) <;> eff

@[effect low] theorem can_finset_Icc_finite :
    Can (ALL (α : Type u) [ERep α] [Preorder α] [LocallyFiniteOrder α],
      finData α ⟶ₑ decLeE α ⟶ₑ getE (@Finset.Icc α _ _)) := by
  eff_intro' α a b
  eff_apply can_finset_of_mem
  · eff
  eff_intro x
  rw [Finset.mem_Icc]
  eff

@[effect low] theorem can_finset_Iic_finite :
    Can (ALL (α : Type u) [ERep α] [Preorder α] [LocallyFiniteOrderBot α],
      finData α ⟶ₑ decLeE α ⟶ₑ getE (@Finset.Iic α _ _)) := by
  eff_intro' α a
  eff_apply can_finset_of_mem
  · eff
  eff_intro x
  rw [Finset.mem_Iic]
  eff

@[effect low] theorem can_finset_Ici_finite :
    Can (ALL (α : Type u) [ERep α] [Preorder α] [LocallyFiniteOrderTop α],
      finData α ⟶ₑ decLeE α ⟶ₑ getE (@Finset.Ici α _ _)) := by
  eff_intro' α a
  eff_apply can_finset_of_mem
  · eff
  eff_intro x
  rw [Finset.mem_Ici]
  eff

@[effect] theorem can_finset_Ico :
    Can (ALL (α : Type u) [ERep α] [Preorder α] [LocallyFiniteOrder α],
      getE (@Finset.Icc α _ _) ⟶ₑ decLeE α ⟶ₑ getE (@Finset.Ico α _ _)) := by
  eff_intro' α a b
  eff_apply can_finset_subset α _ (Finset.Icc a b) Finset.Ico_subset_Icc_self
  · eff
  eff_intro x _
  rw [Finset.mem_Ico]
  eff

@[effect] theorem can_finset_Ioc :
    Can (ALL (α : Type u) [ERep α] [Preorder α] [LocallyFiniteOrder α],
      getE (@Finset.Icc α _ _) ⟶ₑ decLeE α ⟶ₑ getE (@Finset.Ioc α _ _)) := by
  eff_intro' α a b
  eff_apply can_finset_subset α _ (Finset.Icc a b) Finset.Ioc_subset_Icc_self
  · eff
  eff_intro x _
  rw [Finset.mem_Ioc]
  eff

@[effect] theorem can_finset_Ioo :
    Can (ALL (α : Type u) [ERep α] [Preorder α] [LocallyFiniteOrder α],
      getE (@Finset.Icc α _ _) ⟶ₑ decLeE α ⟶ₑ getE (@Finset.Ioo α _ _)) := by
  eff_intro' α a b
  eff_apply can_finset_subset α _ (Finset.Icc a b) Finset.Ioo_subset_Icc_self
  · eff
  eff_intro x _
  rw [Finset.mem_Ioo]
  eff

@[effect] theorem can_finset_Iio :
    Can (ALL (α : Type u) [ERep α] [Preorder α] [LocallyFiniteOrderBot α],
      getE (@Finset.Iic α _ _) ⟶ₑ decLeE α ⟶ₑ getE (@Finset.Iio α _ _)) := by
  eff_intro' α a
  eff_apply can_finset_subset α _ (Finset.Iic a) Finset.Iio_subset_Iic_self
  · eff
  eff_intro x _
  rw [Finset.mem_Iio]
  eff

@[effect] theorem can_finset_Ioi :
    Can (ALL (α : Type u) [ERep α] [Preorder α] [LocallyFiniteOrderTop α],
      getE (@Finset.Ici α _ _) ⟶ₑ decLeE α ⟶ₑ getE (@Finset.Ioi α _ _)) := by
  eff_intro' α a
  eff_apply can_finset_subset α _ (Finset.Ici a) Finset.Ioi_subset_Ici_self
  · eff
  eff_intro x _
  rw [Finset.mem_Ioi]
  eff

@[effect] theorem can_finset_uIcc :
    Can (ALL (α : Type u) [ERep α] [Lattice α] [LocallyFiniteOrder α],
      getE (@Finset.Icc α _ _) ⟶ₑ getE (fun x y : α => x ⊓ y) ⟶ₑ
      getE (fun x y : α => x ⊔ y) ⟶ₑ
      getE (@Finset.uIcc α _ _)) := by
  unfold Finset.uIcc
  eff

/-! ## Tests -/

example : Can (semiEqE (WithTop (WithBot ℕ))) := by eff

example : Can (semiringOps (WithTop ℕ)) := by eff

example : Eff (fun m n : ℤ => (Finset.Ioo m n).max) := by eff

example :
    Can (INPUT (n : ℕ) (a b : Fin n), getE (Finset.Icc a b)) := by
  eff

end OAI.NumberTheory.Transcendence.Effective
