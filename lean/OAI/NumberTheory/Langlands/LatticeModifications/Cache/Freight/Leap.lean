module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Leap.Lunar
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Orbit

/-! Leap tours. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

variable {U : UFrame I} {R : Region M} {P : Aglet I → Prop} {a b : Aglet I}

theorem lunar (bank : BankZone U R)
    (h : Libration U R (fun a => a.root _) P a b) :
    ∃ s : Tour (Leap M) a b, s.Nodes P ∧ s.All (fun f => f.Rises U R) := by
  induction h with
  | @refl x hx =>
      obtain ⟨f,g⟩ : ∃ f : Leap M x x, f.Rises U R := Shoot.rises_wire bank x _ _
      exact ⟨.atom f,⟨hx,hx⟩,g⟩
  | step hx hy f g => exact ⟨.atom f,⟨hx,hy⟩,g⟩
  | symm _ ih =>
      obtain ⟨s,u,v⟩ := ih
      exact ⟨s.symm,u,v⟩
  | trans _ _ ih k =>
      obtain ⟨s,u,v⟩ := ih
      obtain ⟨t,r,q⟩ := k
      exact ⟨s.trans t,⟨u,r⟩,⟨v,q⟩⟩

theorem dance {H : Hedge M} (stock : WellStocked H.st.U H.st.K H.st.F)
    (role : HasRole H.st.U H.roles) (money : Wealth M)
    (bank : BankZone H.st.U R)
    (u : H.Ready a) (v : H.Ready b) (eq : a.width = b.width) :
    ∃ s : Tour (Leap M) a b, s.Nodes (fun x => H.Ready x ∧ x.width = a.width) ∧
      s.All (fun f => f.Rises H.st.U R) :=
  lunar bank (Hedge.librateAglet stock role money bank _ u v rfl eq.symm)
