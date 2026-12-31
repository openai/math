module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Match.Pair
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Match.Win
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Visible

/-!
# Local alignment metric
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Match

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

variable {γ : ReturnGerm B.P}

def slow (hd : IsCover B D) (hg : γ.Good) (z : TimeGroup G) : Chart D γ :=
  ⟨fun _ => z, .inl ⟨_,rfl⟩, hd, hg⟩

def fast (hd : IsCover B D) (hg : γ.Good) (z : TimeGroup G) : Chart D γ :=
  ⟨fun n => z * tauBack n, .inr (scale_back_lim _), hd, hg⟩

variable (hd : IsCover B D) (hg : γ.Good)

def lag (θ z : TimeGroup G) (q : Probe B D) (d : ℝ) (k : G) : ℝ :=
  dist ((slow hd hg z).atWin d q.A q.Y)
    ((fast hd hg (z * θ⁻¹)).atWin d q.A (q.face k)) / d

variable [GermExactAPI] (θ z : TimeGroup G) (q : Probe B D) {c d : ℝ}

omit [TopologicalSpace G] [MeasurableSpace G] [GermExactAPI] in
theorem double (X Y : γ.Cut (B.R.ofN q.A) d) (h : rk X = rk Y) :
    dist X Y = 2 * gap X Y := by
  change gap X Y + gap Y X = _
  unfold gap
  rw [inf_comm, h]
  ring

theorem lag_eq (k) : lag hd hg θ z q d k =
    2 * (gap ((slow hd hg z).atWin d q.A q.Y)
      ((fast hd hg (z * θ⁻¹)).atWin d q.A (q.face k)) / d) := by
  rw [lag, double q, mul_div_assoc]
  rw [Chart.rank _ _ q.mem, Chart.rank _ _ (q.face_mem k), Probe.face, q.mem.rk_turn]

theorem lag_mono [SpCylAPI] (h : c ≤ d) (k) : lag hd hg θ z q c k ≤ lag hd hg θ z q d k := by
  rw [lag_eq, lag_eq]
  unfold Chart.atWin
  exact mul_le_mul_of_nonneg_left (win_mono _ _ _ hg h) (by norm_num)

theorem lag_tri (h : 0 < d) (k k' : G) :
    lag hd hg θ z q d k ≤ lag hd hg θ z q d k' + dist (q.face k') (q.face k) ∧
      dist (q.face k') (q.face k) ≤ lag hd hg θ z q d k' + lag hd hg θ z q d k := by
  have eq := (fast hd hg (z * θ⁻¹)).metric d (q.face_mem k') (q.face_mem k)
  rw [max_eq_left h.le] at eq
  rw [show dist (q.face k') (q.face k) = _ from ((div_eq_iff h.ne').mpr
    (eq.trans (mul_comm ..))).symm]
  unfold lag
  rw [← add_div, ← add_div]
  exact ⟨div_le_div_of_nonneg_right (dist_triangle ..) h.le,
    div_le_div_of_nonneg_right (dist_triangle_left ..) h.le⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Match
