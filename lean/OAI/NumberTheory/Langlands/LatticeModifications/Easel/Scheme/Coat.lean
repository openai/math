module

public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Drift

/-!
# Payable words have positive surplus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Easel

open Supply


namespace Scheme

open Vacuum Dust Finset

variable {S : Scheme} {d : Draft} {T : Tray} {A B C : Tokens} {m : Marker}

/-- Eligibility, hereditary. -/
def Coat (S : Scheme) (A : Tokens) :=
  (∀ t ∈ A, S.tone t.addr.lane ≠ .literal) ∨ (∀ t ∈ A, S.tone t.addr.lane ≠ .old)

lemma Coat.mono (h : S.Coat B) (s : A ⊆ B) : S.Coat A :=
  h.imp (fun r _ k => r _ (s k)) (fun r _ k => r _ (s k))

lemma dust_empty_iff : S.dust d A = ∅ ↔ A.Plain := by
  let h := dials d
  rw [dust,eq_empty_iff_forall_notMem]
  constructor
  · intro a t ht F e
    have n : 0 < (S.brush h t).p.g := by
      rw [brush]
      simp only [e]
      split
      · exact Nat.mul_pos (by decide) h.M_pos
      · exact h.v.2
    exact a _ (mem_biUnion.mpr ⟨t,ht,mem_image_of_mem _ (mem_range.mpr n)⟩)
  · intro p y a
    obtain ⟨t,k,s⟩ := mem_biUnion.mp a
    have : (S.brush (dials d) t).p.g = 0 := by
      rw [brush]; dsimp only
      split
      · rfl
      · rfl
      · exact (p t k _ ‹_›).elim
    simp [Brush.grains,this] at s

lemma net_plain (p : A.Plain) : S.net d A = S.width (S.base d A) := by
  simp [net,dust_empty_iff.mpr p,debit]

lemma Legible.surplus (h : S.Legible d T) (a : A ⊆ T.kit.tokens)
    (x : 0 ≤ A.width S.col) (p : S.Coat A) (n : ¬ A.Plain) :
    (dials d).beta ≤ S.net d A := by
  suffices z : ∃ t ∈ A, (dials d).beta ≤ S.gain (dials d) t by
    obtain ⟨_,k,q⟩ := z
    apply le_trans _ (sub_le_self _ x)
    rw [h.net_diff a]
    exact q.trans (single_le_sum (fun _ _ => gain_nonneg ..) k)
  obtain ⟨u,j,F,e⟩ : ∃ u ∈ A, ∃ F, u.kind = .dust F := by
    simpa [Tokens.Plain] using n
  rcases p with b|b
  · exact ⟨_,j,by simp [gain,e,b _ j]⟩
  obtain ⟨t,k,l,g⟩ : ∃ t ∈ A, ∃ l, t.kind = .step l := by
    by_contra! r
    refine x.not_gt (sum_neg' ?_ ⟨_,j,by rw [h.width_dust (a j) e]; norm_num⟩)
    intro t k
    cases g : t.kind with
    | step => exact (r _ k _ g).elim
    | dust => rw [h.width_dust (a k) g]; norm_num
    | mark => simp [Token.width,g]
  exact ⟨_,k,by simpa [gain,g,b _ k,le_sub_iff_add_le'] using (dials d).enlarged_lo⟩

end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.Easel
