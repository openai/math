module
public import OAI.NumberTheory.RankCircuits.MW.Ticket.Batch

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj Tally Book Label Ticket IPred

set_option synthInstance.maxSize 4096
set_option autoImplicit false

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {B : Book C} {X : C.Obj} {I : NSA.Obj.{0}}

/-- Prefix joins witness the small join *and its entropy chain rule*. -/
structure TicketJoin (P : I → B.Ticket X) (L : IPred I → B.Ticket X) : Prop where
  legal : Legal L
  low {s i} : i ∈ s → P i ≤ L s
  high {s R} : (∀ i, i ∈ s → P i ≤ R) → L s ≤ R

theorem TicketJoin.chain [G.Small I] {P : I → B.Ticket X} {L : IPred I → B.Ticket X}
    (h : TicketJoin P L) (R)
    (sm : G.res (hcard I) ≼ₐ[B.r] 1)
    (lp : Legal P := by legal) :
    (L fullP).m R =ₐ[B.r] Scale.sum (fun i => (P i).m (L (past i) ⊔ R)) := by
  have := h.legal
  have bot := le_iff.mp (h.high (s:=emptyP) (R:=R) (by simp))
  calc
    _ =ₐ[B.r] (L fullP).m R - (L emptyP).m R := by trop only [bot,m_nn (L emptyP) R]
    _ =ₐ[B.r] _ := by
      rw [← telescope (fun s => (L s).m R)]
      focus_sum; intro i
      let s := past i
      have l : L (plus i s) ≤ P i ⊔ L s := by
        refine h.high ?_
        intro k hk
        rcases mem_plus.mp hk with rfl|g
        · exact sub₁
        · exact (h.low g).trans sub₂
      have r : P i ⊔ L s ≤ L (plus i s) :=
        supLE (h.low (by simp)) (h.high fun k kx => h.low (by simp [kx]))
      unfold s at l r
      trop only [Ticket.chain (P i) (L (past i)) R, mono_right l R, mono_right r R]

end OAI.NumberTheory.RankCircuits.MW
