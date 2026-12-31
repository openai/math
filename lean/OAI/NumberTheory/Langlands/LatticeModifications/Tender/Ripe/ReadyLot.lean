module

public import OAI.NumberTheory.Langlands.LatticeModifications.Quote

/-!
# The microscopic test reduction
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands


namespace LatticeModifications.Tender

open Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {B : Backdrop}
  {I : Type} {U : UFrame I} {X : I → WireSys B.N} {p : Purse S X}
  {f : Face} {A : Badges} {z : I → Badge → ℕ}

lemma Ripe.works_on (h : Ripe p U f) (r : Terrain.On U f A z) :
    Agenda.Works (agendas p) U A z where
  pass a ha := by
    by_cases e : a.slots.card = 1
    · obtain ⟨x,hx⟩ := h.rich a z ⟨r.sub ha, e⟩
      exact ⟨x, pass_iff.mpr (fun _ => hx)⟩
    · let x : Bid S X (lot a z) := fun _ => ⊥
      exact ⟨x, pass_iff.mpr (fun k => (e k).elim)⟩
  after a ha y hy x hx := by
    refine pass_iff.mpr fun e => h.supple a z ⟨r.sub ha, e⟩ x (pass_iff.mp hx e) y ?_
    exact fun b hb k => pass_iff.mp (hy b hb) k

end LatticeModifications.Tender
end OAI.NumberTheory.Langlands
