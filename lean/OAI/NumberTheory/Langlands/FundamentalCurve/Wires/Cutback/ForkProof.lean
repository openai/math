module

import OAI.NumberTheory.Langlands.AcBasic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Cutback
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Wired
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.WireLaws
import OAI.NumberTheory.Langlands.FundamentalCurve.WireBasic

/-!
# Kernel forks after transverse cutbacks
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Cutback

open scoped Ac

variable {G : Ground} {A : Arena G} {k : Type} [Field k]
  {W : Wires A k} {X K Q : W.C}
open bip

/-- Pull back biproduct corners. -/
def fork (i : IsoA X (bip K Q)) : Fork X where
  K := K
  Q := Q
  ker :=
    { i := inl ≫ₐ i.inv
      p := i.hom ≫ₐ fst
      ip := by simp }
  quot :=
    { i := inr ≫ₐ i.inv
      p := i.hom ≫ₐ snd
      ip := by simp }
  total := by
    simp only [Corner.e, Mor.seq_assoc, ← Mor.seq_add]
    rw [← Mor.seq_assoc fst, ← Mor.seq_assoc snd, ← Mor.add_seq, total]
    simp

theorem kernel (h : W.Cutback) (f : Mor X X) (p : Mor X Q)
    (i : IsoA X (bip K Q)) (he : f ≫ₐ p = i.hom ≫ₐ snd)
    (hr : W.rank (f ≫ₐ p) = W.rank f) :
    (fork i).IsKernel f where
  zero := h.cancel _ hr (by rw [he]; simp [fork,Corner.e])
  split := ⟨p ≫ₐ inr ≫ₐ i.inv, by rw [← Mor.seq_assoc, he]; rfl⟩

variable [W.Laws]

theorem rat_lift {f : Mor X K} {g : Mor X Q} (hf : W.rat f) (hg : W.rat g) :
    W.rat (lift f g) :=
  W.score.rat_add (seq.rat hf (clear_inl ..).rat) (seq.rat hg (clear_inr ..).rat)

omit [W.Laws] in
lemma square (f : Mor X X) (S T : W.C) :
    f ▷ₐ (S ⊗ₒ T) ≫ₐ (tAssoc X S T).inv =
      (tAssoc X S T).inv ≫ₐ f ▷ₐ S ▷ₐ T := by
  have h := tAssoc_nat f (aid S) (aid T)
  rw [tMap_aid] at h
  have e := congrArg (fun g => (tAssoc X S T).inv ≫ₐ g ≫ₐ (tAssoc X S T).inv) h
  simpa [Mor.seq_assoc] using e.symm

lemma full (h : W.Cutback) (f : Mor X X) (hf : W.rat f) :
    ∃ (S K Q : W.C) (i : IsoA (X ⊗ₒ S) (bip K Q)),
      W.size S = 1 ∧ W.rat i.hom ∧ (fork i).IsKernel (f ▷ₐ S) := by
  obtain ⟨S,Q,p,hs,hp,q,r⟩ := h.trim f
  obtain ⟨T,K,t,i,ht,ht',e⟩ := h.fill _ (r.trans q.symm)
  have st : W.size (S ⊗ₒ T) = 1 := by rw [W.size_tensor, hs, ht, one_mul]
  have c := clear_tAssoc X S T
  let a := (tAssoc X S T).symm
  have ac : W.Clear a.hom := W.clear_inv c
  refine ⟨_,_,_,a.trans i,st,seq.rat ac.rat ?_, ?_⟩
  · rw [e]
    exact rat_lift ht' ((whisker _ (W := W) (by rw [ht]; exact zero_lt_one)).rat_iff.mpr
      (seq.rat ((whisker _ (by rw [hs]; exact zero_lt_one)).rat_iff.mpr hf) hp))
  · have t0 : 0 < W.size T := ht.symm ▸ zero_lt_one
    have k : f ▷ₐ _ ≫ₐ a.hom ≫ₐ p ▷ₐ T =
        a.hom ≫ₐ (f ▷ₐ S ≫ₐ p) ▷ₐ T := by
      change _ ≫ₐ (tAssoc X S T).inv ≫ₐ _ = _
      rw [wr_seq, ← Mor.seq_assoc, square, Mor.seq_assoc]
      rfl
    apply kernel h _ (a.hom ≫ₐ p ▷ₐ T)
    · rw [k]
      change _ = (a.hom ≫ₐ i.hom) ≫ₐ snd
      rw [e, Mor.seq_assoc, lift_snd]
    · rw [k]
      have r1 := (W.pre _ ac).rank ((f ▷ₐ S ≫ₐ p) ▷ₐ T)
      have r2 := (whisker _ t0).rank (f ▷ₐ S ≫ₐ p)
      have r3 := (whisker _ (st.symm ▸ zero_lt_one)).rank f
      exact r1.trans ((mul_one _).trans (r2.trans ((congrArg₂ _ r (ht.trans st.symm)).trans r3.symm)))

variable [IsEmpty A.Pt]

omit [W.Laws] in
lemma strict {f : Mor X K} (hf : W.rat f) :
    W.score.Strict f := ⟨hf,isEmptyElim⟩

public theorem kerSplit (h : W.Cutback) : W.KerSplit := by
  intro X f hf
  obtain ⟨S,K,Q,i,hs,hi,hk⟩ := h.full f hf
  have j := (inverse i).rat hi
  refine ⟨S,fork i,zero_lt_one.trans_eq hs.symm,hk,⟨⟨?_,?_⟩,⟨?_,?_⟩⟩⟩
  · exact strict (seq.rat (clear_inl ..).rat j)
  · exact strict (seq.rat hi (clear_fst ..).rat)
  · exact strict (seq.rat (clear_inr ..).rat j)
  · exact strict (seq.rat hi (clear_snd ..).rat)

end OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Cutback
