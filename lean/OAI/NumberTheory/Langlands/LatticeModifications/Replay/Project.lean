module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Append
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Receiver.Broadcast
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Soundproof
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Circuit.Heard.CircuitStep
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Hearing tests at a quotient -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open scoped Ac

open _root_.CategoryTheory Recording

variable {R : Route} {h : Colors (R.X 0)} {P : Partner (R.X 0) R.f}
variable {E : R.LastEdge} {F : Film E P h}
variable {D : Ac.{0}} [Tensor D] [Abel D] [Measured D]


variable {U V : (R.X 1).Act} {N : (R.X 0).Act}
variable {K J : Type} [Fintype K] [Fintype J]


lemma Note.span_push (d : U ⟶ V) (a : Note E U) :
    (a.pass (R.γ.map d)).span = a.span ≫ E.S.map d := by
  dsimp only [span,pass]
  erw [E.L.map_comp, Category.assoc, ← Category.assoc ((R.γ ⋙ E.L).map d), E.β.naturality d]
  rw [Category.assoc, a.m.naturality]
  simp

namespace Receiver

variable (r : Receiver F D)

set_option backward.isDefEq.respectTransparency.types false in
lemma sound_push (d : U ⟶ V) (a : K → Note E U) {W} (x : Beats r.rhs (fun i => r.lhs (a i).A) W) :
    r.sound (fun i => (a i).pass (R.γ.map d)) x = r.sound a x ≫ₐ r.play (E.S.map d) := by
  simp only [sound,echo,Note.span_push,Mor.sum_seq,Mor.seq_assoc]
  apply Finset.sum_congr rfl
  intro i _
  rw [← play_comp]; rfl

lemma sound_verse (a : K → Note E U) (d : V ⟶ U) (b : J → Note E V)
    {W} (x : Beats r.rhs (fun i => r.lhs (a i).A) W)
    (y : Beats r.rhs (fun j => r.lhs (b j).A) W) :
    r.sound (verse a d b) (Beats.both x y) = r.sound a x + r.sound b y ≫ₐ r.play (E.S.map d) := by
  rw [← sound_push]; unfold sound; rw [Fintype.sum_sum_type]; rfl


open Circuit

variable [Flex D]

lemma tail_post {d : V ⟶ U} {c : E.S.obj U ⟶ N}
    {a : K → Note E U} {b : J → Note E V} {δ η ε p q : ℝ} {M : Layout r.rhs}
    (nn : 0 ≤ δ+η)
    (post : Post d c δ) (full : r.Full b η) (q0 : 0 ≤ q)
    (cost : ∑ j, len D (r.lhs (b j).A) ≤ q)
    (h : Heard M (r.test (verse a d b)) p ε) :
    Heard M (r.tail a c) (p+q) (ε+(δ+η)) := by
  have e : r.play (E.S.map d) ≫ₐ r.play c = 0 := by rw [← play_comp,post.1,play_zero]
  refine h.project q0 cost ?_ ?_
  · intro W x y
    unfold tail test
    have k := (len D).rk_seq_le_left (r.sound (verse a d b) (Beats.both x y)) (r.play c)
    erw [sound_verse]
    erw [sound_verse, Mor.add_seq,Mor.seq_assoc,e,Mor.seq_zero,add_zero] at k
    exact k.trans (le_add_of_nonneg_right nn)
  · intro W x
    obtain ⟨z,hz⟩ := Soundproof.fix e (δ := δ)
      (by rw [volume_hit,loudness,loudness]; exact post.2) (r.sound a x)
    obtain ⟨y,hy⟩ := full W z
    refine ⟨y,?_⟩
    unfold test tail
    erw [sound_verse,show r.sound b y = z + (r.sound b y - z) by abel,Mor.add_seq,← add_assoc,
      ← add_assoc _ δ]
    exact ((len D).rk_add_le ..).trans
      (add_le_add hz (((len D).rk_seq_le_left ..).trans hy))

end Receiver
end OAI.NumberTheory.Langlands.LatticeModifications.Replay
