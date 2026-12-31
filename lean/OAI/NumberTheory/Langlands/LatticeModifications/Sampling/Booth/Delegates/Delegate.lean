module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Fair

/-! # Delegating to another booth -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Booth
open Filter

variable {J D : Type} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
  {P : Plaques J D} {X : Type} {B C : Booth P X}

structure Delegates (B C : Booth P X) : Prop where
  ball : B.ball = C.ball
  safe : ∀ {a x c}, C.safe a x c → B.safe a x c
  tape : ∀ {a b u}, B.tape a b u → C.tape a b u

namespace Delegates
variable [SMul J X] (h : B.Delegates C)
         {V : ℝ → Prop} {T : PatrolTeam P X} {F : Tolls P}
         {wt} {r : ℕ} {I ξ ε c d j : ℝ}

include h

lemma served {L} (hs : C.Served ξ c d j L) : B.Served ξ c d j L where
  safe a r x hx g hg := h.safe (hs.safe a r x hx g hg)
  finds a b u he hl := by
    rw [h.ball]
    exact hs.finds a b u (h.tape he) hl

lemma market (hs : C.Market T F r ξ ε c d j) : B.Market T F r ξ ε c d j := by
  unfold Market
  rw [h.ball]
  exact hs.imp fun _ hs => ⟨hs.1,hs.2.1,h.served hs.2.2⟩

lemma fair (hs : C.Fair V F r) : B.Fair V F r := by
  intro ξ hξ ε hε c₀
  obtain ⟨_,_,x,y,u,v,_,e⟩ := hs ξ hξ ε hε c₀
  exact ⟨_,_,x,y,u,v,_,e.mono fun _ => h.market⟩

lemma soldBy (hs : C.SoldBy T wt r I ξ ε c d j) : B.SoldBy T wt r I ξ ε c d j := by
  unfold SoldBy
  rw [h.ball]
  exact hs.imp fun _ hs => ⟨hs.1,hs.2.1,h.served hs.2.2⟩

lemma openForSale (hs : C.OpenForSale V wt r I) : B.OpenForSale V wt r I := by
  intro ξ hξ ε hε c₀
  obtain ⟨_,_,x,y,u,v,_,e⟩ := hs ξ hξ ε hε c₀
  exact ⟨_,_,x,y,u,v,_,e.mono fun _ => h.soldBy⟩

lemma sold (hs : C.Sold wt r I ξ ε c d j) : B.Sold wt r I ξ ε c d j :=
  hs.imp fun _ hs => ⟨hs.1,h.served hs.2⟩

lemma sellable (hs : C.Sellable V wt r I) : B.Sellable V wt r I := by
  intro ξ hξ ε hε c₀
  obtain ⟨_,_,x,y,u,v,e⟩ := hs ξ hξ ε hε c₀
  exact ⟨_,_,x,y,u,v,e.mono fun _ => h.sold⟩

end Delegates
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Booth
