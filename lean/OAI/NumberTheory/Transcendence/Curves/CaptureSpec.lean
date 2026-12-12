module

public import OAI.NumberTheory.Transcendence.Curves.Integrals.Frame
public import OAI.NumberTheory.Transcendence.Groups.MatrixField
import OAI.NumberTheory.Transcendence.Groups.RSys.Period

/-!
# Capturing curve periods in matrices

Tuple form of the ordinary loop-field theorem, for application in EI and EP etc.
-/

@[expose] public section
namespace OAI.NumberTheory.Transcendence.Curves

open Drive Groups

variable {K : IntermediateField ℚ ℂ}

/-- (Nonempty) finite sum of loop vertices of covers. -/
inductive Loops : ∀ {ι : Type} [DecidableEq ι] [Fintype ι], Vertex K ι → Prop
  | frame {L : Line K} (hL : 2 ≤ (L.poles (algebraMap K ℂ)).card)
      (A : Cover L) (hA : GeoConn K A) {α : Type} [Finite α] [DecidableEq α]
      (F : PathFrame K A α) (he : F.x = F.y)
      (j : ℕ) (hj : 0 < j) : Loops (F.vertex j)
  | sum {ι κ : Type} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
      {V : Vertex K ι} {W : Vertex K κ} :
      Loops V → Loops W → Loops (V.sum W)

class LoopCapture : Prop where
  capture (E : IntermediateField ℚ ℂ) [NumberField E]
    {s : Set ℂ} (hs : s.Finite) (h : s ⊆ periodField) :
    ∃ (K : IntermediateField ℚ ℂ), NumberField K ∧ E ≤ K ∧ Complex.I ∈ K ∧
      ∃ (ι : Type) (_ : DecidableEq ι) (_ : Fintype ι) (V : Vertex K ι),
        Loops V ∧ s ⊆ matrixField qbar V.P

lemma matrixField_sum {ι κ : Type} [DecidableEq ι] [Fintype ι]
    [DecidableEq κ] [Fintype κ] (V : Vertex K ι) (W : Vertex K κ) :
    matrixField qbar (V.sum W).P = matrixField qbar V.P ⊔ matrixField qbar W.P :=
  matrixField_glSum qbar V.P W.P

lemma LoopCapture.lower [LoopCapture] (E : IntermediateField ℚ ℂ) [NumberField E]
    (M : IntermediateField qbar ℂ)
    (h : ∀ (K : IntermediateField ℚ ℂ) [NumberField K], E ≤ K → Complex.I ∈ K →
      ∀ (L : Line K), 2 ≤ (L.poles (algebraMap K ℂ)).card →
      ∀ (A : Cover L), GeoConn K A →
      ∀ {α : Type} [Finite α] [DecidableEq α] (F : PathFrame K A α), F.x = F.y →
      ∀ j : ℕ, 0 < j → matrixField qbar (F.vertex j).P ≤ M) :
    periodField ≤ M := by
  intro z hz
  obtain ⟨K,_,hK,hI,ι,_,_,V,hV,hz⟩ :=
    capture E (Set.finite_singleton z) (Set.singleton_subset_iff.mpr hz)
  suffices matrixField qbar V.P ≤ M from this (hz rfl)
  clear hz
  induction hV with
  | frame hL A hA F he j hj => exact h K hK hI _ hL A hA F he j hj
  | sum _ _ ih jh => rw [matrixField_sum]; exact sup_le ih jh

end OAI.NumberTheory.Transcendence.Curves
