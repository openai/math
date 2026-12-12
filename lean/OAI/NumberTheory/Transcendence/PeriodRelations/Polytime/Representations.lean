module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.FiniteTypes

/-!
# Choosing representations, freezing canonical instances
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Polytime

/-- Optional rule: a subsingleton element is static if the type is. -/
theorem static_subsingleton :
    CanPT (ALLP (α : Type) [Subsingleton α] (x : α),
      StaticHigh α ⟶ₚ Static x) := by
  pt_intro α s x _
  obtain hn : Nonempty α := ⟨x⟩
  rw [Subsingleton.elim x (Classical.choice hn)]
  pt!

@[pt_rule low] theorem static_fintype :
    CanPT (ALLP (α : Type) (inst : Fintype α),
      StaticHigh α ⟶ₚ Static inst) := by
  pt_intro α f _
  pt_apply static_subsingleton
  pt!

@[pt_rule low] theorem static_decEq :
    CanPT (ALLP (α : Type) (inst : DecidableEq α),
      StaticHigh α ⟶ₚ Static inst) := by
  pt_intro α f _
  pt_apply static_subsingleton
  pt!

@[pt_rule low] theorem static_decidable :
    CanPT (ALLP (p : Prop) (inst : Decidable p),
      Static p ⟶ₚ Static inst) := by
  pt_intro p f _
  pt_apply static_subsingleton
  pt!

@[pt_rule low] theorem static_decPred :
    CanPT (ALLP (α : Type) (p : α → Prop) (inst : DecidablePred p),
      StaticHigh α ⟶ₚ Static p ⟶ₚ Static inst) := by
  pt_intro α p f _ _
  pt_apply static_subsingleton
  pt!

/-- Choose a representation of a finite type by indices. -/
@[implicit_reducible] def finiteRep (α : Type) [Finite α] : PRep α :=
  ⟨fun x => Get (Finite.equivFin α x)⟩

theorem finiteRep_good :
    CanPT (ALLP (α : Type) [Finite α],
      StaticHigh α ⟶ₚ
      @StaticFin α (finiteRep α) ∧ₚ @CompactP α (finiteRep α)) := by
  pt_intro α h _
  pt_freeze α h =>
    let := finiteRep α
    pt_split
    · pt_apply staticFinIntro'
      · pt
      · pt_apply enum_transfer _ _ (Finite.equivFin α).symm (Finite.equivFin α).symm.bijective
        · pt
        · pt_intro i
          pt_change Get (Finite.equivFin α ((Finite.equivFin α).symm i))
          rw [Equiv.apply_symm_apply]
          pt
      · pt_intro x
        pt_obtain i he : FINDP i, Finite.equivFin α x = i
        · pt_use Finite.equivFin α x
          · pt_change Get x; pt
          · rfl
        pt_have : Static i
        · pt_apply fin_static _ pt_arrow i <;> pt
        rw [show x = (Finite.equivFin α).symm i by rw [← he]; simp]
        pt!
    · pt_intro (x,hx)
      pt_change Get (Finite.equivFin α x) at hx
      pt_change ShortP (Finite.equivFin α x)
      pt

theorem choose_rep :
    CanPT (ALLP (α : Type) [Finite α],
      StaticHigh α ⟶ₚ
      SOMEP [PRep α], StaticFin α ∧ₚ CompactP α) := by
  pt_intro α _ _
  pt_use finiteRep α
  pt_apply finiteRep_good
  pt

example : CanPT (ALLP (α : Type) [Fintype α] [DecidableEq α],
    StaticHigh α ⟶ₚ Static (fun x : α => Finset.univ.erase x)) := by pt!

example : CanPT (ALLP (α : Type) [Finite α],
    StaticHigh α ⟶ₚ SOMEP [PRep α], EnumP α) := by
  pt_intro α _ _
  pt_obtain inst := choose_rep α
  · pt
  pt_use inst
  pt

end OAI.NumberTheory.Transcendence.PeriodRelations.Polytime
