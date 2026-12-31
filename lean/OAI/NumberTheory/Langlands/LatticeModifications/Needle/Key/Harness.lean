module

public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Key

/-!
# Test harness
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Needle

open scoped Ac
open Dust


variable {α : Type} [DecidableEq α] {K : Ac.{0}} [Tensor K] {m : Mill K α}

namespace Key

lemma test_zero {k : Key m} {c : Cell α} {X : K} {p : Mor X (m.cell c).col} :
    p ≫ₐ k.test c = 0 ↔ p ≫ₐ (m.cell c).d = 0 ∧ ∀ a, p ≫ₐ k.watch c a = 0 := by
  unfold test
  constructor
  · intro h
    constructor
    · simpa using congrArg (· ≫ₐ bip.fst) h
    intro a
    have h := congrArg (· ≫ₐ bip.snd) h
    simp only [Mor.seq_assoc,bip.lift_snd,Mor.zero_seq] at h
    simpa using congrArg (· ≫ₐ bipro.proj _ a) h
  rintro ⟨d,g⟩
  apply bip.ext_in
  · simpa
  apply bipro.ext_in
  intro a
  rw [Mor.seq_assoc p,bip.lift_snd,Mor.seq_assoc,bipro.lift_proj,g]
  simp

lemma watch_zero {k : Key m} {c : Cell α} {X : K} {p : Mor X (m.cell c).col} {a : Pair c.G} :
    p ≫ₐ k.watch c a = 0 ↔
      p ≫ₐ bipro.proj _ a.lo ≫ₐ k.select c.A c.G a.j = p ≫ₐ bipro.proj _ a.lo := by
  erw [watch,Mor.seq_sub,Mor.seq_aid,Mor.seq_sub,sub_eq_zero,eq_comm]
  rfl

end Key

end OAI.NumberTheory.Langlands.LatticeModifications.Needle
