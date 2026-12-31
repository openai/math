module

public import Mathlib.MeasureTheory.Group.Convolution
public import OAI.Probability.Langlands.CallSecants

/-!
# Contact: single-fault events

In a tensor-prefix of width `w`, compare the event at level 0
and at the middle. Lower bounds that count the extra
mass when one tensorand takes the second event
and all others take the first. Hence additive propagation of
relative fault weights `a` measuring prefix rise.
Used to detect *necessity* of a duration criterion for rectangle flatness
(MS4 rates:contact).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Duration

open _root_.MeasureTheory Set

/-- Relative gain `a` by the middle of negative width `w`,
compared to a lower bound `m` at zero. -/
structure Rise (μ : Measure ℝ) (w m a : ℝ) : Prop where
  nonneg : 0 ≤ m
  base : m ≤ μ.real (Ici 0)
  mid : m * (1+a) ≤ μ.real (Ici (-(w/2)))

namespace Rise

open Probability.Langlands

variable {μ ν : Measure ℝ} {w m n a b : ℝ}

theorem dirac (hw : 0 < w) : Rise (Measure.dirac 0) w 1 0 where
  nonneg := by norm_num
  base := by simp [Measure.real]
  mid := by
    rw [Measure.real, Measure.dirac_apply_of_mem (mem_Ici.mpr (by linarith))]
    simp

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

private theorem union_bound (t : ℝ) (ht : t ≤ 0) :
    μ.real (Ici 0) * ν.real (Ici t) +
      (μ.real (Ici t) - μ.real (Ici 0)) * ν.real (Ici 0)
        ≤ (μ ∗ ν).real (Ici t) := by
  rw [← measureReal_sdiff (Ici_subset_Ici.mpr ht) measurableSet_Ici,
    ← measureReal_prod_prod, ← measureReal_prod_prod, ← measureReal_union,
    Measure.conv, Measure.real, Measure.real, Measure.map_apply measurable_add measurableSet_Ici]
  · refine measureReal_mono ?_
    rintro ⟨x,y⟩ (h|h) <;> change t ≤ x+y
    · exact le_add_of_nonneg_of_le h.1 h.2
    · exact le_add_of_le_of_nonneg h.1.1 h.2
  · exact disjoint_left.mpr fun _ h k => k.1.2 h.1
  · exact (measurableSet_Ici.diff measurableSet_Ici).prod measurableSet_Ici

theorem conv (hw : 0 < w) (h : Rise μ w m a) (k : Rise ν w n b) :
    Rise (μ ∗ ν) w (m*n) (a+b) where
  nonneg := mul_nonneg h.nonneg k.nonneg
  base := by
    apply (mul_le_mul h.base k.base k.nonneg measureReal_nonneg).trans
    simpa using union_bound (μ := μ) (ν := ν) 0 le_rfl
  mid := by
    have ht : -(w/2) ≤ 0 := by linarith
    have sub := Ici_subset_Ici.mpr ht
    apply le_trans _ (union_bound _ ht)
    linarith only [
      mul_le_mul_of_nonneg_right h.mid k.nonneg,
      mul_le_mul_of_nonneg_left k.mid h.nonneg,
      mul_le_mul_of_nonneg_right h.base (sub_nonneg.mpr (k.base.trans (measureReal_mono sub))),
      mul_le_mul_of_nonneg_left k.base (sub_nonneg.mpr (measureReal_mono (μ := μ) sub))
    ]

theorem length (hw : 0 < w) (h : Rise μ w m a) {f : ℝ → ℝ}
    (hf : CallSecants μ f) (h0 : 0 ≤ f 0) :
    m * (1+a/2) * w ≤ f (-w) := by
  have ht : -w < -(w/2) := by linarith
  have hs : -(w/2) < 0 := by linarith
  linarith only [
    h0, hf.upper_closed ht, hf.upper_closed hs,
    mul_le_mul_of_nonneg_right h.base hw.le,
    mul_le_mul_of_nonneg_right h.mid hw.le
  ]

end Rise

end OAI.NumberTheory.Langlands.LatticeModifications.Duration
