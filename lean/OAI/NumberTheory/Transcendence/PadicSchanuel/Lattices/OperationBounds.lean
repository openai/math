module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.PresentationLattice
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.ColumnCosts
-- Reuse private shear algebra without duplication.
import all OAI.NumberTheory.Transcendence.Schanuel.Presentation.LatticeLaws
import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.LatticeOperations

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
variable [HasFullValueGroup]

/-!
# Volume estimates for presentation operations

Finite volume estimates pass to the limit and give the volume-defect identity.

Nonarchimedean analogue of
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.LatticeLaws`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Matrix Classical OAI.Analysis Filter Topology

variable {ι : Type}

lemma PP.total_sum_estₚ [ValuedVolumeLaws] (b : ValuedVolumeData) {X Y : Type} [Fintype X] [Fintype Y]
    (p : PP X) (q : PP Y) {r : ℝ}
    (hp : p.portLayout.rad ≤ r) (hq : q.portLayout.rad ≤ r) :
    |(p.sum q).totalₚ b - (p.totalₚ b + q.totalₚ b)| ≤
      (p.size + q.size) * r * Real.log 2 := by
  let : ∀ i : Bool, Fintype (bif i then Y else X)
    | false => ‹Fintype X›
    | true => ‹Fintype Y›
  have h := ValuedVolumeLaws.sigma b (p.sides q) (r := r) (by rintro (_|_); exact hp; exact hq)
  rw [sum, ValuedVolumeLaws.reindex, add_comm, add_comm p.size]
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat] at h
  exact h

private lemma rad_mildₚ {W : ValuedEnvironment ι} {d : Bulk ι} {X Y : Frame ι}
    (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) :
    W.Mild (fun i => ((p.pp i).portLayout.rad + (q.pp i).portLayout.rad) / W.eps i) := by
  simpa only [add_div] using p.rad.add q.rad

variable {W : ValuedEnvironment ι} {d : Bulk ι} {X Y Z : Frame ι}

namespace SoundProof

private lemma sizesₚ (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) :
    W.Mild (fun i => ((p.pp i).size + (q.pp i).size) / d i) := by
  simpa only [add_div] using p.size.add q.size

private lemma vol_sumₚ [ValuedVolumeLaws] (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) :
    (p.sum q).vol = p.vol + q.vol := by
  let r i := Real.log 2 * ((p.pp i).portLayout.rad + (q.pp i).portLayout.rad)
  have hr : W.Mild (fun i => r i / W.eps i) := by
    simpa only [r,mul_div_assoc] using
      (rad_mildₚ p q).const_mul (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  simp only [ValuedPresentation.vol,ValuedPresentation.sum_pp,← trim_add,← add_div]
  apply Pace.trim_ratio_eq (sizesₚ p q)
    (fun _ => add_nonneg (PP.size_nonneg _) (PP.size_nonneg _)) hr
  exact .of_forall fun i => by
    dsimp only [r]
    rw [mul_comm (Real.log 2), ← mul_assoc]
    exact PP.total_sum_estₚ _ _ _ (le_add_of_nonneg_right (PortLayout.rad_nonneg _))
      (le_add_of_nonneg_left (PortLayout.rad_nonneg _))

private lemma vol_leₚ [ValuedVolumeLaws] {p q : ValuedPresentation W d X} (l : p.Lit q 1) :
    p.vol ≤ q.vol := by
  obtain ⟨a,ha,h⟩ := l
  let r i := 100 * ((p.pp i).portLayout.rad + (q.pp i).portLayout.rad + W.t i + a i)
  have hr : W.Mild (fun i => r i / W.eps i) := by
    simpa only [r,mul_div_assoc,add_div] using
      (((rad_mildₚ p q).add W.mild_t).add ha).const_mul (by norm_num : (0:ℝ) ≤ 100)
  apply Pace.trim_ratio_le (sizesₚ p q)
    (fun _ => add_nonneg (PP.size_nonneg _) (PP.size_nonneg _)) hr
  refine h.mono ?_
  rintro i ⟨E,hc,hl⟩
  exact ValuedVolumeLaws.mono (W.bell i) hc hl

/-! Defect identity.

Apply a determinant-one shear to q ⊕ p, with rows acting by
(y,x) ↦ (y-Mx, x). Then take first projection and fiber over zero.
Their volumes add to the original volume. The two terms are the
merge and guard up to literal equivalence.
-/

@[implicit_reducible]
private def firstₚ (p : ValuedPresentation W d (X.sum Y)) : ValuedPresentation W d X :=
  p.push X _ (fun _ => Surj.fst _ _)

private lemma vol_flagₚ [ValuedVolumeLaws] (p : ValuedPresentation W d (X.sum Y)) :
    (firstₚ p).vol + (ValuedPresentation.fiber p).vol = p.vol := by
  simp only [ValuedPresentation.vol, ← trim_add, ← add_div, firstₚ, ValuedPresentation.fiber, ValuedPresentation.push_pp, ValuedVolumeLaws.fiber]

variable (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) (M : Mats Y X)

/-- Sheared representative. -/
@[implicit_reducible]
private def pairₚ : ValuedPresentation W d (Y.sum X) :=
  (q.sum p).push (Y.sum X) _ (fun i => surj_shear (M i))

private lemma vol_pairₚ [ValuedVolumeLaws] :
    (pairₚ p q M).vol = p.vol + q.vol := by
  rw [add_comm, ← vol_sumₚ]
  simp only [pairₚ, ValuedPresentation.vol, ValuedPresentation.push_pp, ValuedVolumeLaws.gl, det_shear, map_one,
    Real.log_one, mul_zero, add_zero]

variable [ValuedArrowLaws]

private lemma into_fiberₚ (r : ValuedPresentation W d X) :
    r.Lit (ValuedPresentation.fiber (pairₚ p q M)) 1 ↔ r.Lit (p.guardAlong q M) 1 := by
  rw [ValuedPresentation.lit_guardAlong, and_comm, ← ValuedPresentation.lit_rows]
  simp only [ValuedPresentation.Lit, ValuedPresentation.fiber, pairₚ, ValuedPresentation.push_pp, PP.Action, sol_fiber_shear, Pi.one_apply,
    Matrix.mul_one, one_mulVec]
  rfl

private lemma out_firstₚ (r : ValuedPresentation W d Y) :
    (firstₚ (pairₚ p q M)).Lit r 1 ↔ (p.merge q M).Lit r 1 := by
  simp only [firstₚ, pairₚ, ValuedPresentation.push_lit, Pi.one_apply, Matrix.one_mul, shear,
    fromCols_mul_fromBlocks, Matrix.zero_mul, add_zero, ValuedPresentation.lit_cols, ValuedPresentation.merge_lit]
  change (q.Lit r 1 ∧ p.Lit r (-M)) ↔ (p.Lit r M ∧ q.Lit r 1)
  exact ⟨fun h => ⟨by simpa using h.2.neg,h.1⟩, fun h => ⟨h.2,h.1.neg⟩⟩

private lemma defectₚ [ValuedVolumeLaws] :
    (p.merge q M).vol + (p.guardAlong q M).vol = p.vol + q.vol := by
  rw [← vol_pairₚ p q M, ← vol_flagₚ]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact le_antisymm
      (vol_leₚ ((out_firstₚ ..).mp (ValuedPresentation.lit_one _)))
      (vol_leₚ ((out_firstₚ ..).mpr (ValuedPresentation.lit_one _)))
  · exact le_antisymm
      (vol_leₚ ((into_fiberₚ ..).mpr (ValuedPresentation.lit_one _)))
      (vol_leₚ ((into_fiberₚ ..).mp (ValuedPresentation.lit_one _)))

end SoundProof

theorem ValuedLatticeLaws.of_totals [ValuedArrowLaws] [ValuedVolumeLaws] : ValuedLatticeLaws where
  valid := {
    sum := SoundProof.vol_sumₚ
    mono := SoundProof.vol_leₚ
    defect p q M := SoundProof.defectₚ p q M
  }

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
