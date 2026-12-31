module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous
public import OAI.NumberTheory.Langlands.LatticeModifications.VocalLaws

/-!
# Rank law on members
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit}
    {R : RateAtlas K} {p : Nat.Primes} {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
    [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
    {f : Fleet R p} {D : Vox R p C}

lemma Fleet.Rigorous.eval_unique (hf : f.Rigorous) (hd : f.has D) :
    Subsingleton (Eval C) := by
  obtain ⟨_,_,h⟩ := hf.represented hd
  exact h.scalar

variable [BT.AptAPI.{0}]

lemma Vocalist.Valid.rankLaw {v : Vocalist R p C} (hv : v.Valid) : v.vox.RankLaw := by
  have := hv.scalar
  exact hv.vocal.rankLaw ..

lemma Fleet.Rigorous.rankLaw (hf : f.Rigorous) (hd : f.has D) :
    D.RankLaw := by
  obtain ⟨_,rfl,h⟩ := hf.represented hd
  exact h.rankLaw

end OAI.NumberTheory.Langlands.LatticeModifications
