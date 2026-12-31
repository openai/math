module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fitted
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet

/-!
# Flotation

On an armor, any wire of rank one is absorbed after stabilization by a rank-one wire.
Spread an active isomorphism, simultaneously with its inverse.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Armor

open scoped Ac

variable (A : Armor)

theorem stable_iso {X Y : A.B.N} (h : A.B.rank X = A.B.rank Y) :
    ∃ E, A.B.rank E = 1 ∧ Nonempty (IsoA (X ⊗ₒ E) (Y ⊗ₒ E)) := by
  obtain ⟨i⟩ := A.B.iso h
  obtain ⟨E, u, hE, _, ⟨f,hf⟩, g,hg⟩ := Bench.HasSpread.two A.spread A.B.S.bank_top
    (A.B.s.supports_top i.hom) (A.B.s.supports_top i.inv)
  refine ⟨E,hE,⟨⟨f,g,A.faithful ?_,A.faithful ?_⟩⟩⟩
  · rw [AF.map_aid, AF.map_seq, hf, hg, ← Active.openR_seq, IsoA.hom_inv, Active.openR_aid]
  · rw [AF.map_aid, AF.map_seq, hf, hg, ← Active.openR_seq, IsoA.inv_hom, Active.openR_aid]

theorem floats {C : Ac} [Abel C] [Measured C] (G : Palet A.B.N C)
    (hr : ∀ X, G.rank X = A.B.rank X) {F : A.B.N} (h : A.B.rank F = 1) :
    G.Floats F := by
  obtain ⟨E, he, ⟨i⟩⟩ := A.stable_iso (A.B.rank_unit.trans h.symm)
  exact ⟨(hr F).trans h, E, (hr E).trans he, ⟨(tLUnit E).symm.trans i⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Armor
