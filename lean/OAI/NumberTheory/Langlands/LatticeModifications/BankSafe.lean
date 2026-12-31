module

import OAI.NumberTheory.Langlands.Length.LengthBipro

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Guard.Safety

/-!
# Buying a whole family safely
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


open scoped Ac

theorem Bench.Eye.rank_sum {B : Bench} {H : Heart} (e : B.Eye H)
    {J : Type} [Fintype J] (A : J → B.N) :
    B.rank (bipro A) = ∑ j, B.rank (A j) := by
  apply mul_left_cancel₀ e.scale_pos.ne'
  rw [← e.len_eval,(len _).iso (e.eval.biproIso _),Length.apply_bipro,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => e.len_eval _

namespace PIT

variable {I : Type} {M : Machine I} {i : I} {H : Heart}

theorem Guard.safeRank_any (e : (M.bench i).Eye H) : (any M).SafeRank i := by
  intro J _ A B h r bank
  obtain ⟨t,st⟩ := (M.bench i).iso_bank bank ((e.rank_sum A).trans h.symm)
  let F := (M.bench i).F
  refine ⟨fun j => F.map (bipro.incl A j) ≫ₐ t.hom, fun j => t.inv ≫ₐ F.map (bipro.proj A j),
    fun _ => ⟨trivial,((M.bench i).s.supports_passive ..).seq st⟩,
    fun _ => ⟨trivial,st.inv.seq ((M.bench i).s.supports_passive ..)⟩, ?_, ?_, ?_⟩
  · intro j
    rw [Mor.seq_assoc,t.hom_inv_seq, ← F.map_seq]
    simp [F]
  · intro j k h
    rw [Mor.seq_assoc,t.hom_inv_seq, ← F.map_seq,bipro.incl_proj_ne _ h]
    simp
  · simp only [Mor.seq_assoc,← Mor.seq_sum]
    simp only [← Mor.seq_assoc, ← Mor.sum_seq, ← F.map_seq, ← F.map_sum]
    rw [bipro.total,F.map_aid,Mor.seq_aid,t.inv_hom]

end PIT

end OAI.NumberTheory.Langlands.LatticeModifications
