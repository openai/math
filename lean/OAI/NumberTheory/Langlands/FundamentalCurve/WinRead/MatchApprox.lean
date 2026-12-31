module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.TangentBasic
public import OAI.NumberTheory.Langlands.WireSys.Attained
import OAI.NumberTheory.Langlands.TensorPP.PPBasic
import OAI.NumberTheory.Langlands.RankPP.RankLip
import Mathlib.Topology.Algebra.Order.Field

/-!
# Approximate matching and descent
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WinRead

open Filter Topology
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S : WireSys C}
variable {X Y : C} {x y z : S.pred X}
variable {H : S.Sub} {p : ℝ → WinRead S}

def Near (p : ℝ → WinRead S) (x y : S.pred X) (ε : ℝ) : Prop :=
  ∀ᶠ d in 𝓝[>] (0:ℝ), dist ((p d).sp x) ((p d).sp y) ≤ d * ε

theorem matches_iff : Matches p x y ↔ ∀ ε > 0, Near p x y ε := by
  constructor
  · intro h ε hε
    filter_upwards [h.eventually (ge_mem_nhds hε), self_mem_nhdsWithin] with d h hd
    rw [mul_comm]
    exact (div_le_iff₀ hd).mp h
  · intro h
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [h _ (half_pos hε), self_mem_nhdsWithin] with d h hd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg dist_nonneg (le_of_lt hd))]
    rw [mul_comm] at h
    exact lt_of_le_of_lt ((div_le_iff₀ hd).mpr h) (half_lt_self hε)

namespace Near

variable {ε δ : ℝ}

theorem mono (h : Near p x y ε) (he : ε ≤ δ) : Near p x y δ := by
  filter_upwards [h, self_mem_nhdsWithin] with d h hd
  exact h.trans (mul_le_mul_of_nonneg_left he (le_of_lt hd))

theorem symm (h : Near p x y ε) : Near p y x ε := by
  filter_upwards [h] with d h
  rwa [dist_comm]

theorem trans (h : Near p x y ε) (k : Near p y z δ) : Near p x z (ε + δ) := by
  filter_upwards [h, k] with d h k
  rw [mul_add]
  exact (dist_triangle ..).trans (add_le_add h k)

variable (hg : ∀ d, (p d).Good d)
include hg

theorem of_dist (h : dist x y ≤ ε) : Near p x y ε := by
  filter_upwards [self_mem_nhdsWithin] with d hd
  apply ((hg d).dist_sp ..).trans
  rw [max_eq_left (le_of_lt hd)]
  exact mul_le_mul_of_nonneg_left h (le_of_lt hd)

theorem cyl (Y : C) (h : Near p x y ε) :
    Near p (S.ten.cyl Y x) (S.ten.cyl Y y) (ε * S.mass Y) := by
  filter_upwards [h] with d h
  rw [(hg d).sp_cyl, (hg d).sp_cyl, (hg d).dist_cyl, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (S.mass_nonneg Y)

theorem of_cyl (hy : 0 < S.mass Y)
    (h : Near p (S.ten.cyl Y x) (S.ten.cyl Y y) (ε * S.mass Y)) :
    Near p x y ε := by
  filter_upwards [h] with d h
  rw [(hg d).sp_cyl, (hg d).sp_cyl, (hg d).dist_cyl, ← mul_assoc] at h
  exact le_of_mul_le_mul_right h hy

theorem map_iso (e : IsoA X Y) (h : Near p x y ε) :
    Near p (S.map e.hom x) (S.map e.hom y) ε := by
  filter_upwards [h] with d h
  have k (x : S.pred X) : (p d).sp (S.map e.hom x) =
      (p d).map e.hom ((p d).sp x) := (hg d).obs.sp_map_iso e x
  rw [k, k]
  exact ((p d).dist_map ..).trans h

variable (hl : ∀ d, (p d).Lights H)
include hl

theorem dist_le (h : Near p x y ε) (hx : H.mem x) (hy : H.mem y) : dist x y ≤ ε := by
  obtain ⟨d, hd, hh⟩ :=
    (Eventually.and (show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin) h).exists
  rw [(hl d).dist_sp (hg d) hx hy, max_eq_left (le_of_lt hd)] at hh
  exact le_of_mul_le_mul_left hh hd

theorem descend [H.sys.Attained] (hy : 0 < S.mass Y)
    {u : S.pred (X ⊗ₒ Y)} (hu : H.mem u)
    (h : Near p (S.ten.cyl Y x) u (ε * S.mass Y)) :
    ∃ v : S.pred X, H.mem v ∧ Near p x v (3 * ε) := by
  have h₁ : Near p (S.ten.cyl12 Y (S.ten.cyl Y x))
      (S.ten.cyl12 Y u) (ε * S.mass Y * S.mass Y) :=
    (h.cyl hg Y).map_iso hg (tAssoc ..)
  have h₂ : Near p (S.ten.cyl13 Y (S.ten.cyl Y x))
      (S.ten.cyl13 Y u) (ε * S.mass Y * S.mass Y) :=
    h₁.map_iso hg ((IsoA.refl X).tensor (tBraid ..))
  have he : S.ten.cyl13 Y (S.ten.cyl Y x) = S.ten.cyl12 Y (S.ten.cyl Y x) := by
    rw [TensorPP.cyl13, TensorPP.cyl12, S.ten.cyl_assoc, S.ten.cyl_iso]
  rw [he] at h₂
  have hd := (h₁.symm.trans h₂).dist_le hg hl (H.map _ (H.cyl _ hu))
    (H.map _ (H.map _ (H.cyl _ hu)))
  obtain ⟨v, hv⟩ := H.sys.descend hy ⟨u,hu⟩
  refine ⟨H.incl v, H.incl_mem _, of_cyl hg hy ?_⟩
  have k : dist u (S.ten.cyl Y (H.incl v)) ≤ ε * S.mass Y + ε * S.mass Y := by
    refine le_of_mul_le_mul_right ?_ hy
    rw [dist_comm, add_mul]
    exact hv.trans hd
  exact (h.trans (of_dist hg k)).mono (by linarith only)

theorem match_limit [H.sys.toRankPP.Complete]
    (ha : ∀ ε > 0, ∃ y : S.pred X, H.mem y ∧ Near p x y ε) :
    ∃ y : S.pred X, H.mem y ∧ Matches p x y := by
  classical
  have h (ε : ℝ) : ∃ y : H.sys.pred X, 0 < ε → Near p x (H.incl y) ε := by
    by_cases hε : 0 < ε
    · obtain ⟨y, hy, hh⟩ := ha ε hε
      exact ⟨⟨y,hy⟩, fun _ => hh⟩
    · exact ⟨⊥, fun h => (hε h).elim⟩
  choose y hy using h
  let l := Filter.map y (𝓝[>] (0:ℝ))
  have hn (ε : ℝ) (he : 0 < ε) : ∀ᶠ z in l, Near p x (H.incl z) ε := by
    rw [eventually_map]
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ge_mem_nhds he)] with r hr hre
    exact (hy r hr).mono hre
  have hcl : Cauchy l := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε he => ?_⟩
    refine ⟨_, hn _ (half_pos (half_pos he)), fun a ha b hb => ?_⟩
    rw [← H.incl.dist_app]
    exact lt_of_le_of_lt
      (((symm ha).trans hb).dist_le hg hl (H.incl_mem _) (H.incl_mem _))
      (by linarith only [he])
  obtain ⟨z, hz⟩ := cauchy_iff_exists_le_nhds.mp hcl
  refine ⟨_, H.incl_mem z, matches_iff.mpr fun ε he => ?_⟩
  have hd : ∀ᶠ a in l, dist a z ≤ ε/2 := hz (Metric.closedBall_mem_nhds _ (half_pos he))
  obtain ⟨a, ha, had⟩ := ((hn _ (half_pos he)).and hd).exists
  rw [← H.incl.dist_app] at had
  exact (ha.trans (of_dist hg had)).mono (by linarith only)

end Near

end OAI.NumberTheory.Langlands.FundamentalCurve.WinRead
