module

public import OAI.NumberTheory.Langlands.Score.Score
import Mathlib.Tactic.Linarith

/-!
# Ramps of growing subobjects

Feed `Score.ramp` any family `p : ℝ → L`. The intended case is
`IsRamp p m`: a growing cut, with linear rate `m`, during ages `0` to
`1`. Then the ramp has the supplied cuts as upper levels (younger
scores higher), and law uniform in `[0,1]` on the participating mass,
plus mass at zero.

This convention is dual to parameterizing by the upper levels directly
(`Score.ofAntitone`). Data outside the age range are ignored. For an
amplitude `T`, use `(Score.ramp p).scale T`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {L : Type*} [CompleteLattice L]

namespace Score

/-- The score ramp over unit ages (nonparticipating part scores zero).
No hypotheses on `p` required: generate the strict levels by younger cuts. -/
def ramp (p : ℝ → L) : Score L :=
  Score.ofAntitone (fun x => if x < 0 then ⊤ else ⨆ t ∈ Set.Ico 0 (1-x), p t)
    (by
      intro x y h
      dsimp only
      by_cases hx : x < 0
      · simp [hx]
      rw [ite_eq_right hx, ite_eq_right (not_lt.mpr ((not_lt.mp hx).trans h))]
      exact iSup₂_le fun t ht => le_iSup₂_of_le t
        ⟨ht.1, ht.2.trans_le (sub_le_sub_left h _)⟩ le_rfl)
    (top_unique (le_iSup_of_le (-1) (by simp)))
    (bot_unique (iInf_le_of_le 1 (by simp)))

theorem gt_ramp {p : ℝ → L} {x : ℝ} :
    (ramp p).gt x = if x < 0 then ⊤ else ⨆ t ∈ Set.Ico 0 (1-x), p t := by
  rw [ramp, gt_ofAntitone]
  by_cases hx : x < 0
  · rw [ite_eq_left hx]
    obtain ⟨y, hxy, hy⟩ := exists_between hx
    exact top_unique (le_iSup₂_of_le y hxy (by rw [ite_eq_left hy]))
  rw [ite_eq_right hx]
  have aux {y} (h : x < y) : ¬y < 0 := not_lt.mpr ((not_lt.mp hx).trans h.le)
  apply le_antisymm
  · refine iSup₂_le fun y hxy => ?_
    rw [ite_eq_right (aux hxy)]
    exact iSup₂_le fun t ht =>
      le_iSup₂_of_le t ⟨ht.1, ht.2.trans_le (sub_le_sub_left hxy.le _)⟩ le_rfl
  · refine iSup₂_le fun t ht => ?_
    obtain ⟨y,hxy,hy⟩ := exists_between (lt_sub_comm.mp ht.2)
    exact le_iSup₂_of_le y hxy (by
      rw [ite_eq_right (aux hxy)]
      exact le_iSup₂_of_le t ⟨ht.1, lt_sub_comm.mp hy⟩ le_rfl)

end Score

/-- From age 0 through age 1, the supplied cuts are nested and grow at rate `m`. -/
structure IsRamp [Ranked L] (p : ℝ → L) (m : ℝ) : Prop where
  mono : MonotoneOn p (Set.Icc 0 1)
  rk_eq {t} (ht : t ∈ Set.Icc (0:ℝ) 1) : rk (p t) = m * t

end OAI.NumberTheory.Langlands
