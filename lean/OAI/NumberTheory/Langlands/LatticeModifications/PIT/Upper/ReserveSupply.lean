module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Reserves
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterBasic

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Cutoff
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Arsenal

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}

theorem reserves (b : e.Basic) : Reserves e := by
  obtain ⟨t,u⟩ := cutoff M b.stock
  refine ⟨?_,t,u.1⟩
  intro z A a
  obtain ⟨x,d,f,rfl⟩ := b.heading.surj z
  obtain ⟨l,v⟩ := b.stock.has_opening
  obtain ⟨X,i,k⟩ := v.signedAmmo b.roles a.spare.roleSpare f
  let y : Word e :=
    ⟨⟨X,⟨x,fun _ => x,d⟩⟩, {
      approaches := .const f
      width := k.mono fun _ k => k.2.2.1
      usage := i }⟩
  exact ⟨y,k.mono (fun _ k => k.1.symm),rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
