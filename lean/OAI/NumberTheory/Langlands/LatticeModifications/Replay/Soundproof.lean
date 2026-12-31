module

public import OAI.NumberTheory.Langlands.Recording.Tests
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith

/-! # Flex corrections -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open scoped Ac

namespace Soundproof
open Recording
variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D] [Flex D]
variable {W X Y Z : D}

lemma sec {p : Mor X Y} (h : p.Epic) : ∃ s : Mor Y X, s ≫ₐ p = aid Y := by
  obtain ⟨a,ha⟩ := Flex.retract _ p.ker.incl_monic
  let t := aid X - (a ≫ₐ p.ker.incl)
  obtain ⟨s,e⟩ := h.exists_desc t (by
    rw [← p.ker.range_incl,Mor.range_le_ker_iff]
    unfold t
    rw [Mor.seq_sub,Mor.seq_aid,← Mor.seq_assoc,ha,Mor.aid_seq,sub_self])
  refine ⟨s,h.cancel.mp ?_⟩
  rw [←Mor.seq_assoc,e]
  simp [t,Mor.sub_seq,Mor.seq_assoc]
  rw [show p.ker.incl ≫ₐ p = 0 by rw [←Mor.range_le_ker_iff,Sb.range_incl],Mor.seq_zero]

lemma lift (f : Mor X Y) (x : Mor W Y) (le : x.range ≤ f.range) :
    ∃ y : Mor W X, y ≫ₐ f = x := by
  obtain ⟨s,hs⟩ := sec f.factor_epic
  have e : s ≫ₐ f = f.range.incl :=
    calc s ≫ₐ f = s ≫ₐ f.factor ≫ₐ f.range.incl := by simp
         _ = _ := by rw [←Mor.seq_assoc,hs,Mor.aid_seq]
  exact ⟨f.range.lift x le ≫ₐ s,by rw [Mor.seq_assoc,e,Sb.lift_incl]⟩


lemma mute (f : Mor X Y) (x : Mor W Y) :
    ∃ y : Mor W X, (len D).rk (x + (y ≫ₐ f)) ≤ (len D).rk (x ≫ₐ f.range.proj) := by
  obtain ⟨s,hs⟩ := sec f.range.proj_epic
  obtain ⟨y,e⟩ := lift f ((x ≫ₐ f.range.proj ≫ₐ s) - x) (by
    conv_rhs => rw [← f.range.ker_proj]
    rw [Mor.range_le_ker_iff]; simp [Mor.sub_seq,Mor.seq_assoc,hs])
  refine ⟨y,?_⟩
  rw [e,add_sub_cancel,← Mor.seq_assoc]
  exact (len D).rk_seq_le_left _ _

lemma fix {f : Mor X Y} {p : Mor Y Z} (e : f ≫ₐ p = 0) {δ : ℝ}
    (h : len D Y ≤ (len D).rk f + (len D).rk p + δ)
    (x : Mor W Y) :
    ∃ y : Mor W X, (len D).rk (x + (y ≫ₐ f)) ≤ (len D).rk (x ≫ₐ p) + δ := by
  obtain ⟨y,w⟩ := mute f x
  refine ⟨y,w.trans ?_⟩
  let g := f.range.desc p (Mor.range_le_ker_iff.mpr e)
  have v := (len D).le_rk_seq_add (x ≫ₐ f.range.proj) g
  rw [← (len D).rk_epic_seq f.range.proj_epic g,Mor.seq_assoc,Sb.proj_desc] at v
  linarith only [v,h,(len D).add f.range.short,show (len D).rk f = len D f.range.obj from rfl]

end Soundproof
end OAI.NumberTheory.Langlands.LatticeModifications.Replay
