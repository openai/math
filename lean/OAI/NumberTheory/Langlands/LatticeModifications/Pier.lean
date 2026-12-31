module

public import OAI.NumberTheory.Langlands.LatticeModifications.Keel
public import OAI.NumberTheory.Langlands.LatticeModifications.Mood
import OAI.NumberTheory.Langlands.LatticeModifications.TagsColumns
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Detecting spirit anywhere
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.OAI.NumberTheory.Langlands.Witt

variable {n p : ℕ} [Fact p.Prime] {E : Type}
    {K : Type} [NormedField K] [IsUltrametricDist K] [CharP K p] [PerfectRing K p]

lemma Profile.dormant_next (P : Profile n E) (σ : Equiv.Perm E) (e) :
    P.Dormant σ (σ e) ↔ P.Dormant σ e := by
  have h e : P.Dormant σ e ↔ ∀ t ∈ P.word, ¬ σ.SameCycle e t.factor := by
    simp [Dormant, Equiv.Perm.SameCycle]
  simp [h]

lemma Step.Modifies.pier_eq {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    {s : Step n E} {t : Rˣ} {L M : Coset n E A R}
    (h : s.Modifies t L M) {e : E} (he : e ≠ s.factor) :
    L.pier e = M.pier e := by
  obtain ⟨x,rfl,rfl⟩ := h
  change Coset.mk _ (fun _ => x e) = Coset.mk _ (fun _ => x e * s.diag t e)
  rw [Step.diag_off _ he,mul_one]

lemma Step.Modifies.red_pier_eq {s : Step n E} {t : (Frame p K)ˣ}
    {L M : Coset n E (WittVector p (unitBall K)) (Frame p K)}
    (h : s.Modifies t L M) {e : E} (he : e ≠ s.factor) :
    L.red.pier e = M.red.pier e := by
  have := congrArg Coset.red (h.pier_eq he)
  cases L; cases M; exact this

namespace Tags.String

variable {P : Profile n E} {σ : Equiv.Perm E} {z : P.Panel → Tag p K}

lemma dormant_pier (x : (ofTag P σ z).String) {e} (he : P.Dormant σ e) (v) :
    (x.lat v).red.pier e = (x.lat (Fin.last _)).red.pier e := by
  induction v using Fin.reverseInduction with
  | last => rfl
  | cast i ih =>
    have he : e ≠ (P.word.get i).factor := by
      simpa only [zpow_zero,Equiv.Perm.one_apply] using
        he _ (List.mem_iff_get.mpr ⟨i,rfl⟩) 0
    exact ((x.leg i).red_pier_eq he).trans ih

lemma spirit_eq (x y : (ofTag P σ z).String) (v) :
    x.spirit = y.spirit ↔
    (x.lat v).red.degreeAt = (y.lat v).red.degreeAt ∧
      ∀ e, P.Dormant σ e → (x.lat v).red.pier e = (y.lat v).red.pier e := by
  classical
  simp only [spirit,Prod.mk.injEq,mood_eq x y v]
  refine and_congr_right fun _ => ?_
  rw [funext_iff]
  refine forall_congr' fun e => ?_
  simp only [show (ofTag P σ z).perm = σ from rfl]
  by_cases he : P.Dormant σ e
  · rw [dormant_pier _ he v,dormant_pier _ he v]
    simp [he]
  · simp [he]

end Tags.String

end OAI.NumberTheory.Langlands.LatticeModifications
