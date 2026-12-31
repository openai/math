module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxOffice.Salary
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTBasicAPI.BasicAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.Carry
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty.IncomeChanges

/-! # Transport of salary by carriers -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty

open _root_.CategoryTheory DG Lab AG AG.Space BoxOffice

variable {R : Roster} {S : Shape R} [ChowBM R.k] [Biv (Space R.k)] [Good (pt R.k)]
    [MarkActionLaws R.p R.k R.n R.E] [WTProgram R]
    {A : Ordnance S} {σ : Type} [Finite σ] {d : Dial S σ}
    {V W : Venue (orthant σ)} {p : (A.alcove d).Bounty V} {q : (A.alcove d).Bounty W}

lemma salary_eq (f : Creator S) (x) :
    f.salary p x = ∑ e ∈ Finset.Iic (S.profile f.i).dim,
      p.income f.i f.j e (MarkCH.act _ (f.make e) (MarkCH.std _ x)) := by
  funext Z
  rw [Finset.sum_apply]
  exact price_apply ..

theorem Carries.salary [WTBasicAPI R] (ready : A.WTReady) (valid : d.Valid)
    {T T'} {u : ℝ} {F : V.C ⟶ W.C} (h : Carries p q F u)
    (v : V.Staffed) (w : W.Staffed) (a : p.Pays T) (b : q.Pays T')
    (f : Creator S) (x) :
    F.collect u (f.salary q x) = f.salary p x := by
  rw [salary_eq, map_sum, salary_eq]
  exact Finset.sum_congr rfl fun _ _ =>
    h.income (WTBasicAPI.state A ready d valid ..) _ v w a b

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook.Bounty
