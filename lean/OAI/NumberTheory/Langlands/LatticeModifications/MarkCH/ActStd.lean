module

public import OAI.NumberTheory.Langlands.LatticeModifications.Inject
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkCH.Action

/-!
# Every vacuum creator acts via a bounded injection
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MarkCH

open CategoryTheory AG AG.Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type} {σ : Equiv.Perm E}
    {w : List (Step n E)} {T : Space k}
variable [Finite E] [ChowBM k] [Biv (Space k)] [Good (pt k)]
    [MarkActionLaws p k n E]
    [MarkProper p k n E] [ProperCancel (Space k)] [ChowPointAPI k]
variable {W : Type*} [AddCommGroup W] [Module ℂ W]
    (ρ : J p k n σ →* Module.End ℂ W)

set_option backward.isDefEq.respectTransparency.types false in
lemma act_std_inject (α : Corr p k [] w) :
    ∃ a, ∃ x : Op (bounded p k σ w a).toPt,
      ∀ v, act ρ α (std ρ v) = inject ρ x v := by
  have aux {U : Space k} (ht : BProper U.toPt)
      (f : U ⟶ marked p k σ w) (x : CH U) :
      ∃ a, ∃ z : Op (bounded p k σ w a).toPt,
        ∀ v, of ρ ht f x v = inject ρ z v := by
    obtain ⟨a,h⟩ := MarkProper.mapsBounded ht f
    rw [of_eq_inject ρ ht h]
    exact ⟨_,_,fun _ => rfl⟩
  simp only [std, point, act_of]
  exact aux _ _ _

end OAI.NumberTheory.Langlands.LatticeModifications.MarkCH
