module

public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Order
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Past invoices give exact split solutions
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Needle

open scoped Ac
open Dust


variable {B : Bench} {H : Heart} {e : B.Eye H}

private lemma loss_inl {X Y : B.N} (f : Mor X Y) (Z : B.N) (e : B.Eye H) :
    e.toll.loss f = e.toll.loss (f ≫ₐ (bip.inl : Mor Y (bip Y Z))) := by
  let l : Mor Y (bip Y Z) := bip.inl
  change B.rank X - e.tariff.rk (e.eval.map f) =
    B.rank X - e.tariff.rk (e.eval.map (f ≫ₐ l))
  congr 1
  apply le_antisymm
  · convert e.tariff.rk_seq_le_left (e.eval.map (f ≫ₐ l)) (e.eval.map bip.fst) using 1
    rw [← AF.map_seq, Mor.seq_assoc]
    simp [l]
  · rw [AF.map_seq]
    apply e.tariff.rk_seq_le_left

variable {m : Mill B.N Badge} {k : Key m} {c : Cell Badge}

private lemma unconstrained (z : ∀ j ∈ c.G, k.e c.G j = aid _)
    {s} (p : Plate e (m.cell c).d s) : Plate e (k.test c) s := by
  have w (a : Pair c.G) : k.watch c a = 0 := by
    erw [Key.watch,Key.select,z _ a.mates.mem,tMap_aid,sub_self,Mor.seq_zero]
  have eq : k.test c = (m.cell c).d ≫ₐ bip.inl := by
    apply bip.ext_in
    · simp [Key.test]
    apply bipro.ext_in; intro a; simp [Key.test,w]
  exact ⟨p.split, by rw [eq,← Mor.seq_assoc,p.kills,Mor.zero_seq],
    by rw [eq,p.rank,←loss_inl]⟩

lemma oldPlate (z : ∀ j ∈ c.G, k.e c.G j = aid _)
    {w : Weave B.N Badge} (eq : m.cell c = w.cell c)
    {F} (v : w.Valid F) (h : w.Sharp e.toll F) (b : c.Fits F) :
    ∃ s, Plate e (k.test c) s ∧ ArrowEq s.up (w.inc c) ∧ ArrowEq s.down (w.retract c) := by
  suffices ∃ s, Plate e (m.cell c).d s ∧ ArrowEq s.up (w.inc c) ∧ ArrowEq s.down (w.retract c) by
    obtain ⟨s,p,r⟩ := this
    exact ⟨s,unconstrained z p,r⟩
  rw [eq]
  exact ⟨⟨_,w.retract c,w.inc c⟩,⟨v.split b,v.complex b,h c b⟩,.rfl,.rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Needle
