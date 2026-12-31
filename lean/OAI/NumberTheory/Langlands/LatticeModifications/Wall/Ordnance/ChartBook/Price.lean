module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Income
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkCH.Action
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedStandard
public import Mathlib.Data.Pi.Interval

/-!
# Creator's price
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook

open AG AG.Space Lab WTProgram

variable {R : Roster} {S : Shape R} [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)]
    [MarkActionLaws R.p R.k R.n R.E] [WTProgram R]
    {A : Ordnance S} {σ : Type} [Finite σ]
    {d : Dial S σ} {V : Venue (orthant σ)}
    (p : (A.alcove d).Bounty V)
    (i : R.I) (j : ℕ)
    (made : ((S.profile i).Aux → ℕ) → Corr R.p R.k [] (S.profile i).word)

def Stamp.cost (μ : (A.alcove d).Stamp) : A.D.plaques.weights →ₗ[ℂ] ℂ :=
  ∑ e ∈ Finset.Iic (S.profile i).dim, (run A d i j e μ) ∘ₗ
    MarkCH.act _ (made e) ∘ₗ MarkCH.std _

lemma Stamp.cost_apply (μ : (A.alcove d).Stamp) (w) :
    μ.cost i j made w =
      ∑ e ∈ Finset.Iic (S.profile i).dim,
        run A d i j e μ (MarkCH.act _ (made e) (MarkCH.std _ w)) := by
  rw [Stamp.cost, LinearMap.sum_apply]
  rfl

abbrev Bounty.price (Z : V.C.Obj) := (p.stamp Z).cost i j made

lemma Bounty.price_apply (Z) (w) :
    p.price i j made Z w =
      ∑ e ∈ Finset.Iic (S.profile i).dim,
        p.income i j e (MarkCH.act _ (made e) (MarkCH.std _ w)) Z := by
  rw [Bounty.price, Stamp.cost, LinearMap.sum_apply]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook
