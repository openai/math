module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Showtime
public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Loud
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Circuit.Heard.CircuitStep
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Receiver.Broadcast
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Project
import OAI.NumberTheory.Langlands.LatticeModifications.Replay.Loud.Retune

/-! # Composing budget profiles -/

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


variable {asks asks' : Mask E → Prop} {c : E.S.obj U ⟶ N} {k n : ℕ} {p ε : ℝ}

lemma Live.relax (l : Live F c asks k n p ε)
    {p' ε'} (hp : p ≤ p') (he : ε ≤ ε') :
    Live F c asks k n p' ε' := by
  obtain ⟨M,v,s,h⟩ := l
  exact ⟨M,v,s.trans hp,fun r _ _ a cnt use => (h r a cnt use).paid hp he⟩

lemma Receiver.tail_id (r : Receiver F D) (a : K → Note E U) :
    r.tail a (𝟙 _) = r.test a := by
  funext W x
  rw [tail,test,play_id,Mor.seq_aid]

/-- Post-censoring the target. -/
lemma Live.post {masks : Finset (Mask E)} {d : V ⟶ U} {q δ η : ℝ}
    (l : Live F (𝟙 (E.S.obj U)) asks k (n + masks.card) p ε)
    (narrow : ∀ m, asks' m → asks m) (ok : ∀ m ∈ masks, asks m)
    (post : Post d c δ) (rich : Rich F V masks q η)
    (q0 : 0 ≤ q) (nn : 0 ≤ δ+η) :
    Live F c asks' k n (p+q) (ε+(δ+η)) := by
  obtain ⟨M,v,s,h⟩ := l
  obtain ⟨b,hb,hv⟩ := rich
  refine ⟨M,v,s.trans (le_add_of_nonneg_right q0),?_⟩
  intro D _ _ _ _ r K _ a cnt use
  refine r.tail_post nn post (hv r).2 q0 (hv r).1 ?_
  rw [←r.tail_id]
  refine h r _ (by simpa using cnt) ?_
  rintro (i|j)
  · exact narrow _ (use i)
  · change asks (b j).m
    rw [hb]
    exact ok _ j.property

lemma Live.climb {d : V ⟶ U} {q δ : ℝ}
    (l : Live F (E.S.map d) asks k n p ε)
    (big : (R.X 1).Q.r (-1/2) (R.γ.obj U) ≤ (R.X 1).Q.rk (-1/2) (R.γ.map d) + δ)
    (loud : Loud F q) (nn : 0 ≤ δ) :
    Live F (𝟙 (E.S.obj U)) asks k n p (ε + n * (q*δ)) := by
  obtain ⟨M,v,s,h⟩ := l
  refine ⟨M,v,s,?_⟩
  intro D _ _ _ _ r K _ a cnt use
  rw [r.tail_id]
  exact (loud.echo d big (fun l => h r _ cnt use)).paid le_rfl
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast cnt)
      (mul_nonneg loud.cost nn)))

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
