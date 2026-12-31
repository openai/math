module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTIssueAPI.IssueAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Almanac

/-!
# The charged almanac

This is the whole prescription: any valid-year palette voucher,
at the same degree and for the legend of the input, can be used.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace WT

open AG Ordnance Lamp

variable (R : Roster)
  [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [ReelBase R] [ReelLegend R]

def charged : Almanac R where
  sign := fun {S} A {_} _ d i j e {b} x w =>
    ∃ (q : Years S b A.floor), ∃ z,
      ∃ (r : (homePost A d q.2.1 i Unit).Recipe j (q.2.1.legend i e x) z),
        r.offer = w

lemma charged_issue {S : Shape R} {A : Ordnance S} {σ : Type} [Finite σ]
    {d : Dial S σ} {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ}
    {b} {x : S.Scroll i b} {w}
    (h : (charged R).sign A d i j e x w) : w.Issued j := by
  obtain ⟨_,_,r,rfl⟩ := h
  exact r.issued

end WT
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
