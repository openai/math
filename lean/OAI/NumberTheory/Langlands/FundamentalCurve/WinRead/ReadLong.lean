module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.Read
import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic
import OAI.NumberTheory.Langlands.TrialLattice
import OAI.NumberTheory.Langlands.ObsBasic

/-! # Long windows from normalized distances. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WinRead

open Combinatorics.Langlands
open Filter PPTerm

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {X : C}

private theorem pair {p : WinRead S} {d : ℝ} (good : p.Good d) (hd : 0 < d)
    (x y : S.pred X) {u v : p.pred X} (ε : ℝ)
    (a : dist u (p.sp x) ≤ ε/3*d)
    (b : dist v (p.sp y) ≤ ε/3*d)
    (h : dist x y - ε/3 ≤ dist (p.sp x) (p.sp y) / d) :
    dist (u ⊔ v) (p.sp (x ⊔ y)) ≤ ε*d ∧
      dist (u ⊓ v) (p.sp (x ⊓ y)) ≤ ε*d := by
  have add :
      dist (u ⊔ v) (p.sp (x ⊔ y)) + dist (u ⊓ v) (p.sp (x ⊓ y)) ≤ ε*d := by
    let s := p.sp x ⊔ p.sp y
    let i := p.sp x ⊓ p.sp y
    refine (add_le_add (dist_triangle _ s _) (dist_triangle _ i _)).trans ?_
    rw [add_add_add_comm]
    refine (add_le_add ((rdist_sup_add_rdist_inf ..).trans (add_le_add a b)) le_rfl).trans ?_
    have ls : s ≤ p.sp (x ⊔ y) := good.obs.le_sp_sup ..
    have li : p.sp (x ⊓ y) ≤ i := good.obs.sp_inf_le ..
    rw [dist_eq_rdist, rdist_eq, sup_eq_right.mpr ls, inf_eq_left.mpr ls,
        dist_eq_rdist, rdist_eq, sup_eq_left.mpr li, inf_eq_right.mpr li,
        good.rk_sp, good.rk_sp, max_eq_left hd.le]
    rw [le_div_iff₀ hd, dist_eq_rdist, rdist_eq, dist_eq_rdist, rdist_eq] at h
    linarith only [h]
  exact ⟨(le_add_of_nonneg_right dist_nonneg).trans add,
    (le_add_of_nonneg_left dist_nonneg).trans add⟩

variable {Ω : Type*} {K : Set Ω} {p : Ω → ℝ → WinRead S}
    (g : ∀ z d, (p z d).Good d)
    (h : ∀ {X} (x y : S.pred X) (ε : ℝ), 0 < ε →
      ∀ᶠ d in atTop, ∀ z ∈ K,
        dist x y - ε ≤ dist ((p z d).sp x) ((p z d).sp y) / d)
include g h

private theorem lat {α : Type*} (t : LatExpr α) (x : α → S.pred X) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d in atTop, ∀ z ∈ K,
      dist (t.eval (fun i => (p z d).sp (x i))) ((p z d).sp (t.eval x)) ≤ ε*d := by
  induction t generalizing ε with
  | leaf =>
    filter_upwards [eventually_ge_atTop 0] with d hd z _
    rw [LatExpr.eval_leaf, LatExpr.eval_leaf, dist_self]
    exact mul_nonneg hε.le hd
  | sup u v hu hv | inf u v hu hv =>
    have he : 0 < ε/3 := by positivity
    filter_upwards [eventually_gt_atTop 0, hu _ he, hv _ he, h (u.eval x) (v.eval x) _ he]
      with d hd a b c z hz
    have := pair (g z d) hd _ _ ε (a z hz) (b z hz) (c z hz)
    first | exact this.1 | exact this.2

public theorem long_of_dist {V : C → Type*} (t : PPTerm V X) (x : ∀ {Y}, V Y → S.pred Y)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ d in atTop, ∀ z ∈ K,
      |rk (t.eval (fun i => (p z d).sp (x i))) / d - rk (t.eval x)| ≤ ε := by
  obtain ⟨Y,j,e,he⟩ := t.exists_tiles
  filter_upwards [eventually_gt_atTop 0, lat g h e (Tile.atVar x) _ hε] with d hd a z hz
  let q := p z d
  have good : q.Good d := g z d
  have b := a z hz
  have eq : (fun u : Tile V Y => (p z d).sp (Tile.atVar x u)) =
      Tile.atVar (fun i => q.sp (x i)) := by
    funext u
    change good.obs.sp _ = Tile.atVar (fun i => good.obs.sp (x i)) u
    cases u with
    | bot => exact good.sp_bot
    | top k =>
      rw [Tile.atVar, Tile.atVar, good.obs.sp_map_of_split _ _ k.eq, SpMap.sp_top]
    | var k i => exact good.obs.sp_map_of_split _ _ k.eq _
  rw [eq, he, he] at b
  have len (P : RankPP C ℝ) (u : P.pred X) : rk (P.map j.f u) = rk u := j.length P.len u
  have k := (abs_rk_sub_le_rdist ..).trans b
  rw [len, good.rk_sp, max_eq_left hd.le, len] at k
  rw [div_sub' hd.ne', abs_div, abs_of_pos hd, div_le_iff₀ hd]
  exact k

end OAI.NumberTheory.Langlands.FundamentalCurve.WinRead
