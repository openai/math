module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Loss
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CalmPositive
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Ream

/-! Damage of a slip, in a single year satisfying positive checks. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Supply.TestWord

variable {f : Face} {K : Kit} {r : ℝ} {A X : Tokens} {m : Marker}

lemma pieces (h : TestWord f K r A m) (hr : 0 ≤ r) (p : Principal A X) :
    TestWord f K r X m ∧ Box f K r (A \ X) ∧ K.Before (A \ X) m.word := by
  have x := h.principal p
  have sub : (A \ X) ⊆ A := Finset.sdiff_subset
  have nil : (A \ X).width = 0 := by rw [Tokens.width_sdiff p.subset,p.width,sub_self]
  refine ⟨x,⟨sub.trans h.valid,h.fits.mono sub,?_,?_,?_⟩,?_⟩
  · rw [nil]; intro _ _; rfl
  · intro _; rw [nil]; exact le_rfl
  · intro _; simpa only [Tokens.widthR,nil,Pi.zero_apply,Rat.cast_zero]
  exact h.marked.before.mono (sdiff_le_sdiff le_rfl x.marked.subset) (by exact le_rfl)

end Supply.TestWord

namespace PIT.Slip

open Supply Insert

variable {I : Type} {M : Machine I} {i : I} {w : Slip M i} {A : Tokens}

lemma boil {p : Lamp (M.bench i)} (g : p.Good) (unit : p.unit = 1)
    {f : Face} {K : Kit} {s v r ε δ η k}
    (c : Checks K f s (M.book i) p.cost v r ε δ η k) (hr : 0 ≤ r) (he : 0 < ε)
    (h : w.Valid A) {m} (t : TestWord f K r A m) :
    p.damage (w.map A) / s.unit m ≤ 4 * ε := by
  obtain ⟨x,b,l⟩ := t.pieces hr h.principal
  rw [← h.rest] at b l
  have dj : Disjoint w.root w.rest := by rw [h.rest]; exact Finset.disjoint_sdiff
  have u : w.root ∪ w.rest = A := by rw [h.rest,Finset.union_sdiff_of_subset h.principal.subset]
  have e : Single p.cost ((M.book i).mul w.root w.rest _) none _ := c.insert x b dj l
  rw [u] at e
  have ok := h.mint
  unfold map
  generalize w.fee = cash at ok ⊢
  revert cash
  generalize w.rest = Y at e u ⊢
  intro cash ok
  rcases ok with ⟨_,_,_,_,h₀,h₁⟩ | ⟨rfl,j⟩
  · have d := g.damage_coin e h₁ (.inl ⟨_,h₀⟩)
    rw [unit,one_mul] at d
    apply le_trans (div_le_div_of_nonneg_right d (s.unit_pos m).le)
    rw [add_div,add_div,mul_div_cancel_right₀ _ (s.unit_pos m).ne',sub_div]
    have xlo := (abs_le.mp (c.rank x)).1
    have ahi := (abs_le.mp (c.rank t)).2
    have width : w.root.widthR = A.widthR := by funext _; rw [Tokens.widthR,Tokens.widthR,h.principal.width]
    rw [width] at xlo
    change ε + ε + (p.cost.rank ((M.book i).v A) / _ -
      p.cost.rank ((M.book i).v w.root) / _) ≤ _
    linarith only [xlo,ahi]
  · rw [Finset.union_empty] at u
    rw [← u,g.damage_iso (put_empty_iso j),zero_div]
    positivity

end PIT.Slip
end OAI.NumberTheory.Langlands.LatticeModifications
