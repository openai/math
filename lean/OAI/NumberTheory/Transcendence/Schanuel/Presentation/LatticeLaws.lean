module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Lattice
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.ColumnCost

public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Matrix Classical Filter Topology

variable {ι : Type}

/-- Error vanishes (one-sided) when bounded by ε times a mild term. -/
lemma Pace.Mild.trim_le {P : Pace ι} {f g k : ι → ℝ} (hk : P.Mild k)
    (h : ∀ᶠ i in P.U, f i ≤ g i + P.eps i * k i) :
    trim P.U f ≤ trim P.U g :=
  trim_le_iff.mpr fun c hc => by
    filter_upwards [h, hk 1 one_pos _ (half_pos hc)] with i h hi
    rw [Real.rpow_one] at hi
    exact h.trans_lt (add_lt_add_right (hi.trans_lt (half_lt_self hc)) _)

lemma PP.total_sum_est [Totals] (b : VolumeData) {X Y : Type} [Fintype X] [Fintype Y]
    (p : PP X) (q : PP Y) {r : ℝ}
    (hp : p.portLayout.rad ≤ r) (hq : q.portLayout.rad ≤ r) :
    |(p.sum q).total b - (p.total b + q.total b)| ≤
      (p.size + q.size) * r * Real.log 2 := by
  let : ∀ i : Bool, Fintype (bif i then Y else X)
    | false => ‹Fintype X›
    | true => ‹Fintype Y›
  have h := Totals.sigma b (p.sides q) (r := r) (by rintro (_|_); exact hp; exact hq)
  rw [sum, Totals.reindex, add_comm, add_comm p.size]
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.card_bool, Nat.cast_ofNat] at h
  exact h

private lemma rad_mild {W : Env ι} {d : Bulk ι} {X Y : Frame ι}
    (p : Rep W d X) (q : Rep W d Y) :
    W.Mild (fun i => ((p.pp i).portLayout.rad + (q.pp i).portLayout.rad) / W.eps i) := by
  simpa only [add_div] using p.rad.add q.rad

variable {W : Env ι} {d : Bulk ι} {X Y Z : Frame ι}

/-- Passing to intensive scale: drop error "size times distance" in comparisons. -/
lemma Pace.trim_ratio_le {P : Pace ι} {u v a r : ι → ℝ}
    (ha : P.Mild (fun i => a i / d i)) (hna : ∀ i, 0 ≤ a i)
    (hr : P.Mild (fun i => r i / P.eps i))
    (h : ∀ᶠ i in P.U, u i ≤ v i + a i * r i) :
    trim P.U (fun i => u i / d i) ≤ trim P.U (fun i => v i / d i) := by
  apply (hr.mul ha (fun i => div_nonneg (hna i) (d.pos i).le)).trim_le
  filter_upwards [h] with i hi
  rw [← mul_assoc, mul_div_cancel₀ _ (P.eps_pos i).ne',
    ← mul_div_assoc, mul_comm (r i), ← add_div]
  exact div_le_div_of_nonneg_right hi (d.pos i).le

lemma Pace.trim_ratio_eq {P : Pace ι} {u v a r : ι → ℝ}
    (ha : P.Mild (fun i => a i / d i)) (hna : ∀ i, 0 ≤ a i)
    (hr : P.Mild (fun i => r i / P.eps i))
    (h : ∀ᶠ i in P.U, |u i - v i| ≤ a i * r i) :
    trim P.U (fun i => u i / d i) = trim P.U (fun i => v i / d i) :=
  le_antisymm
    (trim_ratio_le ha hna hr (h.mono fun _ hi => sub_le_iff_le_add'.mp (abs_sub_le_iff.mp hi).1))
    (trim_ratio_le ha hna hr (h.mono fun _ hi => sub_le_iff_le_add'.mp (abs_sub_le_iff.mp hi).2))

namespace SoundProof

private lemma sizes (p : Rep W d X) (q : Rep W d Y) :
    W.Mild (fun i => ((p.pp i).size + (q.pp i).size) / d i) := by
  simpa only [add_div] using p.size.add q.size

private lemma vol_sum [Totals] (p : Rep W d X) (q : Rep W d Y) :
    (p.sum q).vol = p.vol + q.vol := by
  let r i := Real.log 2 * ((p.pp i).portLayout.rad + (q.pp i).portLayout.rad)
  have hr : W.Mild (fun i => r i / W.eps i) := by
    simpa only [r,mul_div_assoc] using
      (rad_mild p q).const_mul (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  simp only [Rep.vol,Rep.sum_pp,← trim_add,← add_div]
  apply Pace.trim_ratio_eq (sizes p q)
    (fun _ => add_nonneg (PP.size_nonneg _) (PP.size_nonneg _)) hr
  exact .of_forall fun i => by
    dsimp only [r]
    rw [mul_comm (Real.log 2), ← mul_assoc]
    exact PP.total_sum_est _ _ _ (le_add_of_nonneg_right (PortLayout.rad_nonneg _))
      (le_add_of_nonneg_left (PortLayout.rad_nonneg _))

private lemma vol_le [Totals] {p q : Rep W d X} (l : p.Lit q 1) :
    p.vol ≤ q.vol := by
  obtain ⟨a,ha,h⟩ := l
  let r i := 100 * ((p.pp i).portLayout.rad + (q.pp i).portLayout.rad + W.t i + a i)
  have hr : W.Mild (fun i => r i / W.eps i) := by
    simpa only [r,mul_div_assoc,add_div] using
      (((rad_mild p q).add W.mild_t).add ha).const_mul (by norm_num : (0:ℝ) ≤ 100)
  apply Pace.trim_ratio_le (sizes p q)
    (fun _ => add_nonneg (PP.size_nonneg _) (PP.size_nonneg _)) hr
  refine h.mono ?_
  rintro i ⟨E,hc,hl⟩
  exact Totals.mono (W.bell i) hc hl

/-! Defect identity.

Apply a determinant-one shear to q ⊕ p, with rows acting by
(y,x) ↦ (y-Mx, x). Then take first projection and fiber over zero.
Their volumes add to the original volume. The two terms are the
merge and guard up to literal equivalence.
-/

@[implicit_reducible]
private def fiber (p : Rep W d (X.sum Y)) : Rep W d Y where
  pp i := (p.pp i).fiber
  size := by simpa using p.size
  rad := p.rad

@[implicit_reducible]
private def first (p : Rep W d (X.sum Y)) : Rep W d X :=
  p.push X _ (fun _ => Surj.fst _ _)

private lemma vol_flag [Totals] (p : Rep W d (X.sum Y)) :
    (first p).vol + (fiber p).vol = p.vol := by
  simp only [Rep.vol, ← trim_add, ← add_div, first, fiber, Rep.push_pp, Totals.fiber]

section
variable {A B : Type} [DecidableEq A] [DecidableEq B] (M : Matrix B A ℂ)

private def shear : Matrix (B ⊕ A) (B ⊕ A) ℂ := fromBlocks 1 (-M) 0 1

variable [Fintype A] [Fintype B]

private lemma det_shear : (shear M).det = 1 := by
  simp [shear]

private lemma unit_shear : IsUnit (shear M) :=
  (isUnit_iff_isUnit_det _).mpr (by simp only [det_shear, isUnit_one])

private lemma surj_shear : Surj (shear M) :=
  mulVec_surjective_iff_isUnit.mpr (unit_shear M)

private lemma sol_fiber_shear (p : PP (B ⊕ A)) (v : p.portLayout.port → ℂ) (x : A → ℂ) :
    (p.push _ (surj_shear M)).fiber.Sol v x ↔ p.Sol v (fromRows M 1 *ᵥ x) := by
  have e : shear M *ᵥ fromRows M 1 *ᵥ x = PP.pad B x := by
    rw [mulVec_mulVec]
    simp [shear, fromBlocks_mul_fromRows, fromRows_mulVec, PP.pad]
  rw [PP.sol_fiber, PP.sol_push, ← e]
  simp [(mulVec_injective_iff_isUnit.mpr (unit_shear M)).eq_iff]

end

variable (p : Rep W d X) (q : Rep W d Y) (M : Mats Y X)

/-- Sheared representative. -/
@[implicit_reducible]
private def pair : Rep W d (Y.sum X) :=
  (q.sum p).push (Y.sum X) _ (fun i => surj_shear (M i))

private lemma vol_pair [Totals] :
    (pair p q M).vol = p.vol + q.vol := by
  rw [add_comm, ← vol_sum]
  simp only [pair, Rep.vol, Rep.push_pp, Totals.gl, det_shear, norm_one,
    Real.log_one, mul_zero, add_zero]

variable [Kit]

private lemma into_fiber (r : Rep W d X) :
    r.Lit (fiber (pair p q M)) 1 ↔ r.Lit (p.guardAlong q M) 1 := by
  rw [Rep.lit_guardAlong, and_comm, ← Rep.lit_rows]
  simp only [Rep.Lit, fiber, pair, Rep.push_pp, PP.Action, sol_fiber_shear, Pi.one_apply,
    Matrix.mul_one, one_mulVec]
  rfl

private lemma out_first (r : Rep W d Y) :
    (first (pair p q M)).Lit r 1 ↔ (p.merge q M).Lit r 1 := by
  simp only [first, pair, Rep.push_lit, Pi.one_apply, Matrix.one_mul, shear,
    fromCols_mul_fromBlocks, Matrix.zero_mul, add_zero, Rep.lit_cols, Rep.merge_lit]
  change (q.Lit r 1 ∧ p.Lit r (-M)) ↔ (p.Lit r M ∧ q.Lit r 1)
  exact ⟨fun h => ⟨by simpa using h.2.neg,h.1⟩, fun h => ⟨h.2,h.1.neg⟩⟩

private lemma defect [Totals] :
    (p.merge q M).vol + (p.guardAlong q M).vol = p.vol + q.vol := by
  rw [← vol_pair p q M, ← vol_flag]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact le_antisymm
      (vol_le ((out_first ..).mp (Rep.lit_one _)))
      (vol_le ((out_first ..).mpr (Rep.lit_one _)))
  · exact le_antisymm
      (vol_le ((into_fiber ..).mpr (Rep.lit_one _)))
      (vol_le ((into_fiber ..).mp (Rep.lit_one _)))

end SoundProof

theorem Sound.of_estimates [Kit] [Totals] : Sound where
  valid := {
    sum := SoundProof.vol_sum
    mono := SoundProof.vol_le
    defect p q M := SoundProof.defect p q M
  }

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
