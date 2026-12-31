module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Loud
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Receiver.Broadcast
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Project
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Volume
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Circuit.Heard.CircuitStep
import OAI.NumberTheory.Langlands.Price.SplitCells
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! # Hearing via raw cells -/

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

variable {p δ : ℝ}

/-- Lift one note. -/
lemma Loud.lift (h : Loud F p) (d : V ⟶ U)
    (big : (R.X 1).Q.r (-1/2) (R.γ.obj U) ≤ (R.X 1).Q.rk (-1/2) (R.γ.map d) + δ)
    (a : Note E U) (r : Receiver F D) :
    ∃ l, (len D).rk
      (r.echo a - (r.echo (a.retune l) ≫ₐ r.play (E.S.map d))) ≤ p * δ := by
  have x : (R.X 1).Q.Icc (0:ℤ) (0:ℤ) a.A.val := by push_cast; exact a.A.2
  obtain ⟨W,i,j,l,e,_,cost⟩ :=
    Price.OrthoSplit.liftCell (fun _ _ _ => h.law.split) h.law.integral x a.l (R.γ.map d)
  have bill : len D (r.hit (E.L.obj W)) ≤ p * δ := by
    push_cast at cost
    rw [zero_sub,←neg_div] at cost
    rw [r.volume_hit]
    exact ((R.Q 0).r_le_mass ..).trans ((h.bound W).trans
      (mul_le_mul_of_nonneg_left (by linarith only [cost,big]) h.cost))
  have := h.exact.additive
  have e' : a.span - ((a.retune l).span ≫ E.S.map d) =
      E.L.map i ≫ E.L.map j ≫ E.β.app U ≫ a.m.app U := by
    rw [←Note.span_push]
    dsimp only [Note.retune, Note.pass, Note.span]
    rw [←Preadditive.sub_comp,←E.L.map_sub,e,E.L.map_comp,Category.assoc]

  refine ⟨l,?_⟩
  unfold Receiver.echo
  rw [Mor.seq_assoc,← Mor.seq_sub,← r.play_comp,← r.play_sub,e',r.play_comp]
  exact ((len D).rk_seq_le_right ..).trans
    (((len D).rk_seq_le_left ..).trans (((len D).rk_le_tgt _).trans bill))

open Circuit

lemma Loud.echo (h : Loud F p) (d : V ⟶ U)
    (big : (R.X 1).Q.r (-1/2) (R.γ.obj U) ≤ (R.X 1).Q.rk (-1/2) (R.γ.map d) + δ)
    {r : Receiver F D} {M : Layout r.rhs} {a : K → Note E U} {q ε : ℝ}
    (read : ∀ l : (i : K) → ((a i).A.val ⟶ R.γ.obj V), Heard M (r.tail (fun i => (a i).retune (l i)) (E.S.map d)) q ε) :
    Heard M (r.test a) q (ε + Fintype.card K * (p * δ)) := by
  choose l cost using fun i => h.lift d big (a i) r
  refine (read l).approx ?_
  intro W x
  refine (Volume.abs_diff ..).trans ?_
  unfold Receiver.sound
  rw [Mor.sum_seq,←Finset.sum_sub_distrib]
  refine (Volume.rk_sum ..).trans ?_
  rw [← nsmul_eq_mul,← Finset.card_univ,← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  erw [Mor.seq_assoc,← Mor.seq_sub]
  exact ((len D).rk_seq_le_right ..).trans (cost i)

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
