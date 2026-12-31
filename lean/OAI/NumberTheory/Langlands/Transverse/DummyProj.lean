module

public import OAI.NumberTheory.Langlands.Transverse.GraphProj
public import OAI.NumberTheory.Langlands.Sb.SplitCompl
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.Transverse.Dummy

/-!
# Universal simultaneous projections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {r : C → ℝ} {P : PP C}

open Filter

variable [Abel C] [Measured C] [TensorMeasured C] {X Y W : C}

def ProjectsAll (f : Mor (X ⊗ₒ W) (Y ⊗ₒ W)) : Prop :=
  Projects (len C) f (len C Y) 0 ∧
  ∀ A B : Sb Y, IsCompl A B →
    Projects (len C) (f ≫ₐ A.proj ▷ₐ W) (len C A.quot) 0

theorem Strong.projectsAll (h : Strong (len C)) (X Y : C) :
    ∀ᶠ W in batteryFilter (len C), ∃ f : Mor (X ⊗ₒ W) (Y ⊗ₒ W), ProjectsAll f := by
  apply ((h.graphProj X Y).and (batteryFilter.mass _)).mono
  rintro W ⟨⟨f,hf,e⟩,hw⟩
  refine ⟨_,hf.preSplit (bip.inl_fst X Y),?_⟩
  intro A B hb
  obtain ⟨s,hs⟩ := Sb.split_proj_of_compl hb
  obtain ⟨j,hj⟩ := Sb.split_incl_of_compl hb
  have lenY (Z) : len C (Z ⊗ₒ W) = len C Z := by rw [len_tObj, hw, mul_one]
  rw [← lenY] at hf
  rw [← lenY, Mor.seq_assoc]
  refine hf.shorter hw (s := s ▷ₐ W) ?_ hj ?_ ?_
  · rw [← wr_seq, hs, tMap_aid]
  · rw [lenY,lenY,add_comm]
    exact (len C).sb_add_quot A
  · rw [← Mor.seq_assoc (bip.inr ▷ₐ W), e, Mor.aid_seq, ← wr_seq, Sb.incl_proj]
    exact (tRight W).map_zero _ _

/-- A single isomorphism simultaneously for all summands. -/
theorem Strong.simultaneous (h : Strong (len C)) (eq : len C Y = len C X) :
    ∃ W, len C W = 1 ∧
      ∃ e : IsoA (X ⊗ₒ W) (Y ⊗ₒ W), ProjectsAll e.hom := by
  have := batteryFilter.neBot (len_tUnit C) len_tObj
  obtain ⟨W,⟨f,hf⟩,hw⟩ := ((h.projectsAll X Y).and (batteryFilter.mass _)).exists
  exact ⟨W,hw,(hf.1.isIso hw eq).iso,hf⟩

end OAI.NumberTheory.Langlands.Transverse
