module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glaze
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Flags after evaluation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {K C : Ac.{0}} [Abel C] (E : AF K C)
  {X X' Y : K}

lemma InChain.range (d : InChain Y) {f : Mor X Y} {g : Mor X' Y}
    (h : d.mem f) (k : d.mem g) :
    (E.map f).range ≤ (E.map g).range ∨ (E.map g).range ≤ (E.map f).range := by
  rcases d.comparable h k with ⟨a,rfl⟩|⟨a,rfl⟩ <;> rw [AF.map_seq]
  · exact .inl (Mor.range_seq_le ..)
  · exact .inr (Mor.range_seq_le ..)

lemma OutChain.ker (d : OutChain Y) {f : Mor Y X} {g : Mor Y X'}
    (h : d.mem f) (k : d.mem g) :
    (E.map f).ker ≤ (E.map g).ker ∨ (E.map g).ker ≤ (E.map f).ker := by
  rcases d.comparable h k with ⟨a,rfl⟩|⟨a,rfl⟩ <;> rw [AF.map_seq,Mor.ker_seq]
  · exact .inr (Mor.ker_le_pull ..)
  · exact .inl (Mor.ker_le_pull ..)

end OAI.NumberTheory.Langlands.LatticeModifications
