module

public import OAI.NumberTheory.Langlands.IndepPair.ScoreTensor
import OAI.NumberTheory.Langlands.Score.Bounds

/-!
# Operating on finite-step scores
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Score

variable {L : Type*} [CompleteLattice L] {F G : Score L}

open Set

@[simp] theorem finiteStep_zero : (0 : Score L).FiniteStep :=
  finiteStep_constant 0

private theorem finite_strict_sup {ι : Type*} (f : ι → L) (h : (range f).Finite)
    (p : ℝ → ι → Prop) : (range fun t => ⨆ i, ⨆ (_ : p t i), f i).Finite := by
  refine (h.powerset.image sSup).subset ?_
  rintro _ ⟨t, rfl⟩
  exact ⟨_, image_subset_range _ _, sSup_image⟩

theorem finiteStep_iff_gt : F.FiniteStep ↔ (range F.gt).Finite := by
  constructor
  · intro h
    exact finite_strict_sup F.ge h (· < ·)
  · intro h
    unfold FiniteStep
    rw [funext F.ge_eq_iInf_gt]
    exact finite_strict_sup (L := Lᵒᵈ) F.gt h (· > ·)

theorem FiniteStep.map (h : F.FiniteStep) (φ : ℝ → ℝ) (hφ : Monotone φ) :
    (F.map φ hφ).FiniteStep := by
  rw [finiteStep_iff_gt, funext (F.gt_map φ hφ)]
  exact finite_strict_sup F.ge h _

theorem FiniteStep.scale (h : F.FiniteStep) (a : ℝ) :
    (F.scale a).FiniteStep :=
  h.map _ _

variable [Ranked L] [CutOK L]

theorem FiniteStep.map2 (hf : F.FiniteStep) (hg : G.FiniteStep)
    (φ : ℝ × ℝ → ℝ) (hφ : Monotone φ) : (F.map2 G φ hφ).FiniteStep := by
  rw [finiteStep_iff_gt, funext (F.gt_map2 G φ hφ)]
  refine finite_strict_sup _ ?_ _
  refine (Finite.image2 (· ⊓ ·) hf hg).subset ?_
  rintro _ ⟨p, rfl⟩
  exact mem_image2_of_mem (mem_range_self p.1) (mem_range_self p.2)

theorem FiniteStep.add (hf : F.FiniteStep) (hg : G.FiniteStep) :
    (F + G).FiniteStep :=
  hf.map2 hg _ _

variable {M N : Type*}
  [CompleteLattice M] [Ranked M] [CutOK M]
  [CompleteLattice N] [Ranked N] [CutOK N]

theorem FiniteStep.tensor (P : IndepPair L M N) {G : Score M}
    (hf : F.FiniteStep) (hg : G.FiniteStep) : (P.tensor F G).FiniteStep :=
  (hf.mapScore P.leftHom).add (hg.mapScore P.rightHom)

end OAI.NumberTheory.Langlands.Score
