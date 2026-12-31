module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ScaleBalance
public import OAI.NumberTheory.Langlands.LatticeModifications.Loss

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall.Ordnance.ChartBook
open Lab MvPolynomial

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ]
  {A : Ordnance S} {b : A.ChartBook σ} {X : A.Rig}
  {x : b.shelf.Active X} {I : Interval} {j : ℕ}
  {z w : σ → ℝ} {u v : b.Prices} {q : Counter S σ}

lemma face_tint : WT.faceValue q j z ≤ tint q j := by
  rw [WT.faceValue,tint]
  apply Submodule.span_mono
  rintro _ ⟨s,rfl,hs,t,r,h,g⟩
  exact ⟨s,rfl,hs,t,r,_,h,g⟩

/-- Homogeneous choice in `Balance.correction`. -/
lemma Balance.grade (h : Balance x I j z w u v) :
    ∃ D, Offset D (record x (u - I.ratio • v)) ∧ IsHomogeneous D j := by
  rw [map_sub,map_smul]
  obtain ⟨a,b,c,d⟩ := Interval.loss_grade h.gap
    ((tint _ j).sub_mem (face_tint h.face_left) ((tint _ j).smul_mem _ (face_tint h.face_right)))
  exact ⟨a,⟨b,d⟩,c⟩


/-- Combine any finite number of comparisons (e.g., for decorations
by different auxiliary powers) on a sufficiently high rig. -/
lemma balance_sum {ι : Type*} (s : Finset ι) (u v : ι → b.Prices)
    (h : ∀ i ∈ s, Balance x I j z w (u i) (v i)) :
    Balance x I j z w (∑ i ∈ s, u i) (∑ i ∈ s, v i) where
  ripe_left := Submodule.sum_mem _ fun _ hi => (h _ hi).ripe_left
  ripe_right := Submodule.sum_mem _ fun _ hi => (h _ hi).ripe_right
  face_left := by
    rw [map_sum]
    exact Submodule.sum_mem _ fun _ hi => (h _ hi).face_left
  face_right := by
    rw [map_sum]
    exact Submodule.sum_mem _ fun _ hi => (h _ hi).face_right
  gap := by
    rw [map_sum,map_sum,Finset.smul_sum,← Finset.sum_sub_distrib]
    exact Submodule.sum_mem _ fun _ hi => (h _ hi).gap

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.ChartBook
