module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Fix
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Natural
import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Approximating a correlation with finite-cost scalar cuts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open Combinatorics.Langlands

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


theorem scales_tile {R : Arith} [R.NeutralTensor] (A C : R.N) (Y : NC A) :
    ScalesGap (rk Y) (tile A C Y) := by
  constructor
  intro X Z
  have i : tile A C Y X ⊓ tile A C Y Z = tile A C Y (X ⊓ Z) := by
    unfold tile; rw [inf_inf_inf_comm, inf_idem, (wr_scales ..).inf]
  unfold gap
  rw [i, tile_rank, tile_rank]
  ring

namespace Toll

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

variable {C : B.R.N} (s : Stage B D C)
variable {A : B.R.N}

/-- Lower bound on asymptotic payoff at penalty w. -/
def Earns (D : B.R.wires.SubRightAct (TimeGroup G))
    (w : ℝ) (X : ℝ → NC A) (a : ℝ) : Prop :=
  ∀ r < a, ∀ᶠ t in atTop, ∃ Y, Member D A Y ∧ (B.R.ofN A).Rational Y ∧
    r < (B.R.ofN A).rd Y - w * dist (X t) Y

variable {w a b : ℝ} {X Y : ℝ → NC A}

omit [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] in
theorem join (hw : 0 ≤ w) (h : Earns D w X a) (g : Earns D w Y b) :
    Earns D w (fun t => X t ⊔ Y t) (a + b) := by
  intro r hr
  obtain ⟨x,l,u⟩ := exists_between (show r - b < a by linarith)
  filter_upwards [h x u, g (r-x) (by linarith)] with t ⟨U,h,r,p⟩ ⟨V,h',r',p'⟩
  refine ⟨_,h.sup h',r.sup r',?_⟩
  have d := mul_le_mul_of_nonneg_left (cut_sup_dist (X t) (Y t) U V) hw
  linarith [r.rd_super r', nc_rd_nonpos (r.inf r')]

omit [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G] in
theorem shift (hw : 0 ≤ w) (h : Earns D w Y a)
    (near : ∀ t, dist (X t) (Y t) ≤ b) :
    Earns D w X (a - w*b) := by
  intro r hr
  filter_upwards [h (r+w*b) (by linarith)] with t ⟨U,h,r,p⟩
  refine ⟨U,h,r,?_⟩
  have d := mul_le_mul_of_nonneg_left
    ((dist_triangle (X t) (Y t) U).trans (add_le_add_left (near t) _)) hw
  linarith

omit [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem disk (hd : IsCover B D) (w) {Y : NC A} (h : Member D A Y)
    (ry : (B.R.ofN A).Rational Y) {U : NC C} (m : Member D C U) :
    Earns D w (fun t => tile A C Y (turn D C (tauBack t) U))
      ((B.R.ofN A).rd Y * rk U) := by
  intro a ha
  let f (Z : NC C) (z : ℝ) :=
    (B.R.ofN A).rd Y * rk Z + z * rk Y - w * (dist U Z * rk Y)
  have c : Continuous (fun Z => f Z 0) := by
    unfold f
    exact ((continuous_const.mul continuous_rk).add continuous_const).sub
      (continuous_const.mul ((continuous_const.dist continuous_id).mul continuous_const))
  obtain ⟨δ,d,near⟩ := Metric.mem_nhds_iff.mp (c.continuousAt
    (lt_mem_nhds (show a < f U 0 by simpa [f])))
  obtain ⟨Z,mz,rz,z⟩ := m.code hd d
  have p : a < f Z 0 := near (Metric.mem_ball'.mpr z)
  have cf : Continuous (f Z) := by unfold f; fun_prop
  have t : Tendsto (fun t => (B.R.ofN C).rd (turn D C (tauBack t) Z)) atTop (𝓝 0) := by
    simp_rw [mz.rd hd rz, scale_tauBack]
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul_const ((B.R.ofN C).rd Z)
  filter_upwards [(cf.continuousAt.tendsto.comp t).eventually (lt_mem_nhds p)] with t ht
  have r := mz.rat hd rz (tauBack t)
  refine ⟨_, h.tile_mem (mz.move (tauBack t)), ?_, ?_⟩
  · rw [tile_eq]; exact ry.tensor r
  have dr (X Y' : NC C) : dist (tile A C Y X) (tile A C Y Y') = dist X Y' * rk Y :=
    (scales_tile A C Y).map_rdist _ _
  rw [dr, m.dist_eq mz, tile_eq]
  erw [ry.rd_tensor r, mz.rk_turn]
  exact ht

theorem fuel (hw : 0 ≤ w) {Y : NC A} (h : Member D A Y) (ry : (B.R.ofN A).Rational Y) :
    Earns D w (fun t => s.corr t A Y) ((B.R.ofN A).rd Y) := by
  intro a ha
  obtain ⟨ε,he,b⟩ : ∃ ε > (0 : ℝ), a < (B.R.ofN A).rd Y - w * ε := by
    have c : Continuous (fun ε => (B.R.ofN A).rd Y - w * ε) := by fun_prop
    have p : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
    exact (p.and (c.continuousAt.continuousWithinAt.tendsto.eventually
      (lt_mem_nhds (show a < (B.R.ofN A).rd Y - w * 0 by simpa)))).exists
  let P (E : Set G) :=
    Earns D w (fun t => s.strip t A Y E) (((B.R.ofN A).rd Y - w * ε) * vol E)
  suffices g : P univ by
    unfold P at g
    simp only [s.strip_all, vol_all, mul_one] at g
    exact g a b
  apply patch P
  · intro E F e f d h1 h2
    unfold P
    simp only [s.strip_union _ h e f d, vol_union f d, mul_add]
    exact join hw h1 h2
  intro k
  refine ⟨_, near s.cover A Y k he, fun E e sub => ?_⟩
  have c := disk s.cover w (h.move (kLift k)) (h.rat s.cover ry _) (s.member E)
  rw [h.rd s.cover ry, show scale (kLift k) = 1 from Real.exp_zero, one_mul, s.size e] at c
  unfold P
  rw [sub_mul, mul_assoc, mul_comm ε]
  exact shift hw c (fun t => s.error t h e k (fun _ m => sub m))

end Toll

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

variable {C : B.R.N} (s : Stage B D C)

theorem Stage.price {A : B.R.N} {Y : NC A}
    [B.R.Coherent] (h : Member D A Y) (ry : (B.R.ofN A).Rational Y) {ε} (he : 0 < ε) :
    ∀ᶠ t in atTop, ∃ X : NC (A ⊗ₒ C), Member B.D _ X ∧
      (B.R.ofN _).Rational X ∧ dist (s.corr t A Y) X < ε ∧
        (B.R.ofN A).rd Y - ε < (B.R.ofN (A ⊗ₒ C)).rd X := by
  let w := (ε - (B.R.ofN A).rd Y) / ε
  have hw : 0 < w := div_pos (by linarith [nc_rd_nonpos ry]) he
  have we : w * ε = _ := div_mul_cancel₀ _ he.ne'
  filter_upwards [Toll.fuel s hw.le h ry _ (sub_lt_self _ he)] with t ⟨U,m,r,p⟩
  obtain ⟨Z,i,rz,le⟩ :=
    ((invar_all s.cover).mpr (s.scalar t h)).optimize s.cover hw.le
  have g := p.trans_le (le U m r)
  refine ⟨_, (invar_all s.cover).mp i, rz, (mul_lt_mul_iff_right₀ hw).mp ?_,
    g.trans_le (sub_le_self _ (mul_nonneg hw.le dist_nonneg))⟩
  linarith [nc_rd_nonpos rz]

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
