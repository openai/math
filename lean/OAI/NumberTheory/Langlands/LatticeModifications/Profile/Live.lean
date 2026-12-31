module

public import OAI.NumberTheory.Langlands.LatticeModifications.ADLV.Subdiagram
public import OAI.NumberTheory.Langlands.LatticeModifications.Profile.MoveWheel
public import OAI.NumberTheory.Langlands.LatticeModifications.Pier
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Support of the cyclic diagram

Apply the connectivity theorem just on the support.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile

variable {n : ℕ} {E : Type} (P : Profile n E) (σ : Equiv.Perm E)

private lemma reaches (i j : P.Vertex) (e : E) (m : ℕ) :
    ∃ a : ℕ, (P.turn σ ^ a) (i,e) = (j,(σ ^ m) (σ e)) := by
  induction m with
  | zero => exact (reach_turn P σ i e).2 j
  | succ m ih =>
    obtain ⟨a,h⟩ := ih
    obtain ⟨b,g⟩ := (reach_turn P σ j ((σ ^ m) (σ e))).2 j
    exact ⟨b+a,by rw [pow_add, pow_succ', Equiv.Perm.mul_apply, h, g]; rfl⟩

lemma live [Finite E] : (P.diagram σ).Live (fun v => ¬ P.Dormant σ v.2) where
  keep := by
    rintro ⟨i,e⟩
    cases i using Fin.lastCases
    · simp [diagram,turn_last,dormant_next]
    · simp [diagram,turn_next]
  small := by
    rintro ⟨i,e⟩ _
    cases i using Fin.lastCases
    · simp [diagram]
    · simpa [diagram] using Step.beat_le _ _
  active := by
    rintro ⟨i,e⟩ he
    have he : ¬ P.Dormant σ e := he
    unfold Dormant at he
    push Not at he
    obtain ⟨t,ht,k,hk⟩ := he
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ht
    have hc : σ.SameCycle e (P.word.get j).factor := ⟨k,hk⟩
    obtain ⟨m,hm⟩ := hc.apply_left.exists_nat_pow_eq
    obtain ⟨a,ha⟩ := reaches P σ i j.castSucc e m
    rw [hm] at ha
    refine ⟨a,?_⟩
    simp [diagram,ha,Step.beat]
    split <;> decide
  positive := by
    rintro ⟨i,e⟩ _
    obtain ⟨n,h⟩ := (reach_turn P σ i e).1
    exact ⟨n,by simp [diagram,h]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Profile
