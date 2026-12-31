module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Roll
import OAI.Combinatorics.Langlands.ScalesGap.ScalesGapLimit

/-!
# Error at prefix equals distance
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Sight

open Combinatorics.Langlands

open ArithmeticIntersections Arith Filter Set TimeGroup
open scoped Ac

variable {G : Type} [Group G]
variable {R : Arith} [R.NeutralTensor]
variable {D : R.wires.SubRightAct (TimeGroup G)}
variable {C W : R.N}
variable [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {P : PrimePlaces R}
variable (v : Sight P D) [GermSpecAPI]

variable (d : ℝ) (z : TimeGroup G)

theorem dist_mark_pad (p : Pad (R.ofN C) (R.ofN W)) (e : SeedExpr D C) (t : ℝ) :
    dist (v.value d z (p.seed e)) (v.γ.mark _ d t) =
      dist (v.value d z e) (v.γ.mark _ d t) * p.rank := by
  have r := GermCylinderAPI.cyl_right v.γ p.carrier (R.ofN C)
  have i := LI.cylinder v.γ (p.carrier.tensor (R.ofN C)) (R.ofN W) p.e
  let F := LI.mv v.γ (p.carrier.tensor (R.ofN C)) (R.ofN W) p.e d ∘
    v.γ.right p.carrier (R.ofN C) d
  have sc : ScalesGap p.rank F := by
    constructor
    intro X Y
    simp only [F, Function.comp_apply, i.gap_map, r.gap_map, mul_one]
    rfl
  have mark t : F (v.γ.mark _ d t) = v.γ.mark _ d t := by
    unfold F; rw [Function.comp_apply, r.map_mark, i.map_mark]
  unfold value
  rw [Pad.ext_seed, ← p.local_eval v d F sc mark _ z, ← mark, sc.map_dist]
  intro X
  unfold F; rw [Function.comp_apply, v.good.right_bar, LI.bar _ _ _ _ _ v.good]
  rfl

open Polarize
variable {d}

theorem print_error (p : Press C W) (hc : (R.ofN C).rank = 1) (hd : 0 < d)
    (e : SeedExpr D C) (w : List Bool) {x : ℝ} (hx : x ∈ Icc 0 1) :
    dist (v.value d z (printSeed p e w)) (v.γ.mark _ d ((1-x)*d)) =
      error (v.curves d z e w) x * d := by
  have h := Polar.mem hd hx
  unfold printSeed
  rw [dist_mark_pad, p.small, mul_one, dist_eq_rdist, rdist, gap, gap,
    inf_comm (v.γ.mark _ d _), v.γ.rk_mark, max_eq_left hd.le, min_eq_right h.2,
    max_eq_left h.1, stack_mass hc]
  unfold error curves Polar.prefixCurve
  rw [sub_self, zero_mul, v.γ.mark_of_nonpos _ _ le_rfl, inf_top_eq]
  field_simp
  ring

variable [SlopeTensor R]
variable (p : Press C W) (hc : (R.ofN C).rank = 1) (hd : 0 < d)
variable {e : SeedExpr D C}
include hc hd

theorem print_zero {s : ℝ} (hs : s ∈ Icc 0 1)
    (hx : Peak (v.curves d z e []) s 0) (w) :
    dist (v.value d z (printSeed p e w)) ⊥ ≤ updates w s * d := by
  have h := v.curve_law z hc hd e
  have he := v.print_error z p hc hd e w (left_mem_Icc.mpr zero_le_one)
  rw [sub_zero, one_mul, v.γ.mark_of_ge _ le_rfl, error, h.zero, zero_add, mul_zero,
    sub_zero] at he
  rw [he]
  exact mul_le_mul_of_nonneg_right (h.le_if_zero hs hx w) hd.le

theorem print_one {s : ℝ} (hs : s ∈ Icc 0 1)
    (hx : Peak (v.curves d z e []) s 1) (w) :
    dist (v.value d z (printSeed p e w)) ⊤ ≤ (1 - updates w s) * d := by
  have h := v.curve_law z hc hd e
  have he := v.print_error z p hc hd e w (right_mem_Icc.mpr zero_le_one)
  rw [sub_self, zero_mul, v.γ.mark_of_nonpos _ _ le_rfl, error] at he
  rw [he]
  refine mul_le_mul_of_nonneg_right ?_ hd.le
  linarith only [h.ge_if_one hs hx w]

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Sight
