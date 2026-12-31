module

public import OAI.NumberTheory.Langlands.FundamentalCurve.StandardSize.Budget
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Game

/-!
# Joint inventory for the game
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.StandardSize

open Topology.Langlands

open Cardinal Shadow

variable {B : Base} (T : Tower B) [SecondCountableTopology T.K]

theorem level_budget : #T.Level ≤ B.capacity := by
  let g : T.Level → Option (Set T.K)
    | .lie q => some q.kernel
    | .full => none
  have j : Function.Injective g := by
    rintro (q|_) (q'|_) h
    · exact congrArg _ (LieQuotient.ext (SetLike.coe_injective (Option.some.inj h)))
    · contradiction
    · contradiction
    · rfl
  refine (mk_le_of_injective j).trans ?_
  rw [mk_option, mk_set]
  have h : (2 : Cardinal.{0}) ^ #T.K ≤ (2 : Cardinal.{0}) ^ 𝔠 :=
    power_le_power_left (by simp) (small_space T.K)
  exact add_le_of_le (capacity_large B) (h.trans B.continuum_capacity)
    (one_lt_aleph0.le.trans (capacity_large B))

theorem context_budget (B : Base) (Z : Type) : #(Context Z) ≤ B.capacity := by
  let g : (Σ n, Setoid (Fin n)) → Context Z := fun i => ⟨i.1,i.2⟩
  have h : Function.Surjective g := fun ⟨n,p⟩ => ⟨⟨n,p⟩,rfl⟩
  have fin (n) : Finite (Setoid (Fin n)) := Finite.of_injective (@Setoid.r _) (by
    rintro ⟨_,_⟩ ⟨_,_⟩ h
    cases h; rfl)
  exact (mk_le_of_surjective h).trans (mk_le_aleph0.trans (capacity_large B))

/-- All levels and contexts combined. Strict upper bound `B.pool.κ`
by `capacity_lt`. -/
theorem game_budget [B.R.NeutralTensor] :
    (sum fun L : T.Level => sum fun c => #(Inventory (L.gameStage c))) ≤ B.capacity :=
  budget_sum (level_budget T) (fun _ => budget_sum (context_budget ..)
    (fun _ => ordinary _))
