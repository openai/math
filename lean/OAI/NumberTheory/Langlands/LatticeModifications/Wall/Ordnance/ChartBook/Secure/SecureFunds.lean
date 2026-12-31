module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Focus
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Secure
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.IncomeFunds

/-!
# From uniform stamp bounds to linear families at venues

For bounties same chart book and tariff,
the funds bounds are uniform.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook

open AG Lab
variable {R : Roster} {S : Shape R} {A : Ordnance S} {σ : Type} [Finite σ]
variable {b : A.ChartBook σ} {j : ℕ}
variable {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℂ E]

namespace Secure
variable {g : b.Stamp → E →ₗ[ℂ] ℂ}

theorem funds (h : b.Secure j g) (T : Tariff) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ ⦃V : Venue (orthant σ)⦄ ⦃p : b.Bounty V⦄, p.Pays T → V.Staffed →
      ∀ ⦃y r⦄, 0 < r → (∀ u, r ≤ y u) →
        ∀ z, V.Funds (ic y) (C / r ^ j * ‖z‖) (fun X => g (p.stamp X) z) := by
  obtain ⟨C,c,u⟩ := h T
  refine ⟨C,c,?_⟩
  intro V p a v y r hr b z X
  have e : (orthant σ).Pos y := fun w => hr.trans_le (b w)
  refine (u (a.trusted X v) (a.affords X v e.nn) hr b z).trans ?_
  exact le_of_eq (by ring)

theorem focus (h : b.Secure j g) (T : Tariff) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ ⦃V : Venue (orthant σ)⦄ ⦃p : b.Bounty V⦄, p.Pays T → V.Staffed →
        (∀ z, IsCharge (C := V.C.triCat) (fun X => g (p.stamp X) z)) →
        V.Focused C (fun z X => g (p.stamp X) z) := by
  obtain ⟨r,hr,u⟩ := radius (orthant σ).unit_pos
  obtain ⟨C,c,b⟩ := h.funds T
  refine ⟨C / r ^ j, div_nonneg c (pow_nonneg hr.le j), ?_⟩
  intro V p a v n
  exact {
    add _ _ := funext fun _ => map_add _ _ _
    smul _ _ := funext fun _ => map_smul _ _ _
    charge := n
    funds := b a v hr u }

open WTProgram

variable {d : Dial S σ}
variable {i : R.I} {e : (S.profile i).Aux → ℕ}
variable [BM (Space R.k)] [WTProgram R]

theorem focus_income
    {w : E →ₗ[ℂ] MarkCH A.D.wtRep (S.profile i).word}
    (h : (A.alcove d).Secure j (fun μ => run A d i j e μ ∘ₗ w))
    (st : State A d i j e) (T : Tariff) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ ⦃V : Venue (orthant σ)⦄ ⦃p : (A.alcove d).Bounty V⦄,
        p.Pays T → V.Staffed →
        V.Focused C (fun z => p.income i j e (w z)) := by
  obtain ⟨C,c,u⟩ := h.focus T
  exact ⟨C,c,fun _ _ a v => u a v (fun _ => a.income_isCharge st _ v)⟩

end Secure
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook
