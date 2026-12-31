module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadTangent
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic
import OAI.NumberTheory.Langlands.PPTerm.CostTopology
import OAI.NumberTheory.Langlands.RawPP.Length.Mono.CostBound
import OAI.NumberTheory.Langlands.CutsGap
import Mathlib.Topology.Algebra.Order.Field

/-!
# Tangents: basic properties
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WinRead

open Filter Topology

variable {C : Ac.{0}} [Tensor C] {S : WireSys C}
variable {X : C} {x y z : S.pred X}
variable {H : S.Sub} {d : ℝ}

section
variable {q : WinRead S}

theorem Good.dist_cyl (h : q.Good d) (Y : C) {X} (u v : q.pred X) :
    dist (q.ten.cyl Y u) (q.ten.cyl Y v) = dist u v * S.mass Y := by
  simp only [dist_eq_rdist, rdist_eq, ← q.ten.cyl_sup, ← q.ten.cyl_inf, h.rk_cyl, sub_mul]

theorem Lights.dist_sp (hl : q.Lights H) (h : q.Good d) (hx : H.mem x) (hy : H.mem y) :
    dist (q.sp x) (q.sp y) = max d 0 * dist x y := by
  rw [dist_eq_rdist, dist_eq_rdist, rdist_eq, rdist_eq,
    ← hl.sp_sup hx hy, ← hl.sp_inf hx hy, h.rk_sp, h.rk_sp, mul_sub]

theorem Lights.term (hl : q.Lights H) (h : q.Good d)
    {V : C → Type*} (t : PPTerm V X)
    (x : ∀ {Y}, V Y → S.pred Y) (hx : ∀ ⦃Y⦄ (i : V Y), H.mem (x i)) :
    H.mem (t.eval x) ∧ q.sp (t.eval x) = t.eval (fun i => q.sp (x i)) := by
  induction t with
  | var i => exact ⟨hx i, rfl⟩
  | top => exact ⟨H.top, h.sp_top⟩
  | bot => exact ⟨H.bot, h.sp_bot⟩
  | sup _ _ a b =>
    refine ⟨H.sup a.1 b.1, ?_⟩
    rw [PPTerm.eval, PPTerm.eval, hl.sp_sup a.1 b.1, a.2, b.2]
  | inf _ _ a b =>
    refine ⟨H.inf a.1 b.1, ?_⟩
    rw [PPTerm.eval, PPTerm.eval, hl.sp_inf a.1 b.1, a.2, b.2]
  | map f _ a =>
    refine ⟨H.map f a.1, ?_⟩
    rw [PPTerm.eval, PPTerm.eval, hl.sp_map f a.1, a.2]
  | pre f _ a =>
    refine ⟨H.pre f a.1, ?_⟩
    rw [PPTerm.eval, PPTerm.eval, hl.sp_pre f a.1, a.2]

end

variable {p : ℝ → WinRead S}

namespace Matches

theorem refl (x : S.pred X) : Matches p x x := by
  simp only [Matches, dist_self, zero_div]; exact tendsto_const_nhds

theorem symm (h : Matches p x y) : Matches p y x :=
  h.congr fun _ => by rw [dist_comm]

theorem trans (h : Matches p x y) (g : Matches p y z) : Matches p x z := by
  have ht := h.add g
  rw [add_zero] at ht
  refine squeeze_zero' ?_ ?_ ht <;> filter_upwards [self_mem_nhdsWithin] with d hd
  · exact div_nonneg dist_nonneg (le_of_lt hd)
  · rw [← add_div]
    exact div_le_div_of_nonneg_right (dist_triangle ..) (le_of_lt hd)

theorem cyl (h : Matches p x y) (hg : ∀ d, (p d).Good d) (Y : C) :
    Matches p (S.ten.cyl Y x) (S.ten.cyl Y y) := by
  have ht := h.mul_const (S.mass Y)
  rw [zero_mul] at ht
  exact ht.congr fun d => by rw [(hg d).sp_cyl, (hg d).sp_cyl, (hg d).dist_cyl,
    div_mul_eq_mul_div]

theorem unique (h : Matches p x y) (hg : ∀ d, (p d).Good d)
    (hl : ∀ d, (p d).Lights H) (hx : H.mem x) (hy : H.mem y) : x = y := by
  refine dist_eq_zero.mp (tendsto_nhds_unique ?_ h)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d hd
  change 0 < d at hd
  rw [(hl d).dist_sp (hg d) hx hy, max_eq_left hd.le, mul_div_cancel_left₀ _ hd.ne']

end Matches

namespace Tangent

variable {r : ∀ {X}, S.pred X → S.pred X} (h : Tangent p H r)
variable {V : C → Type*}
include h

theorem unique (g : Matches p x y) (hy : H.mem y) : r x = y :=
  ((h.matches' x).symm.trans g).unique h.good h.lights (h.mem _) hy

theorem fixed (hx : H.mem x) : r x = x := h.unique (.refl _) hx

theorem cyl (Y : C) (x : S.pred X) : r (S.ten.cyl Y x) = S.ten.cyl Y (r x) :=
  h.unique ((h.matches' x).cyl h.good Y) (H.cyl Y (h.mem x))

theorem term_dist (t : PPTerm V X) (x : ∀ {Y}, V Y → S.pred Y) :
    Tendsto (fun d => dist (t.eval (fun i => (p d).sp (x i)))
      ((p d).sp (t.eval (fun i => r (x i)))) / d) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun d => t.cost (fun i =>
      dist ((p d).sp (x i)) ((p d).sp (r (x i))) / d))
      (𝓝[>] 0) (𝓝 0) := by
    conv_rhs => rw [← t.cost_zero]
    exact t.tendsto_cost (fun _ i => h.matches' (x i))
  refine squeeze_zero' ?_ ?_ ht <;> filter_upwards [self_mem_nhdsWithin] with d hd
  · exact div_nonneg dist_nonneg (le_of_lt hd)
  · rw [((h.lights d).term (h.good d) t (fun i => r (x i)) (fun _ _ => h.mem _)).2,
      t.cost_post (· / d) (zero_div _) (fun _ _ => add_div ..)]
    simp only [(p d).dist_eq]
    exact div_le_div_of_nonneg_right ((p d).mono.dist_eval ..) (le_of_lt hd)

theorem term_rk (t : PPTerm V X) (x : ∀ {Y}, V Y → S.pred Y) :
    Tendsto (fun d => rk (t.eval (fun i => (p d).sp (x i))) / d)
      (𝓝[>] 0) (𝓝 (rk (t.eval (fun i => r (x i))))) := by
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ =>
    dist_nonneg) ?_ (h.term_dist t x))
  filter_upwards [self_mem_nhdsWithin] with d hd
  change 0 < d at hd
  have f (u : (p d).pred X) (v : S.pred X) :
      dist (rk u / d) (rk v) ≤ dist u ((p d).sp v) / d := by
    have e : rk v = rk ((p d).sp v) / d := by
      rw [(h.good d).rk_sp, max_eq_left hd.le, mul_div_cancel_left₀ _ hd.ne']
    rw [Real.dist_eq, e, ← sub_div, abs_div, abs_of_pos hd]
    exact div_le_div_of_nonneg_right (abs_rk_sub_le_rdist ..) hd.le
  exact f ..

theorem term_le (t u : PPTerm V X) (x : ∀ {Y}, V Y → S.pred Y)
    (he : ∀ᶠ d in 𝓝[>] (0 : ℝ),
      t.eval (fun i => (p d).sp (x i)) ≤ u.eval (fun i => (p d).sp (x i))) :
    t.eval (fun i => r (x i)) ≤ u.eval (fun i => r (x i)) := by
  rw [← inf_eq_left]
  refine eq_of_le_of_rk_ge inf_le_left (le_of_eq
    (tendsto_nhds_unique (h.term_rk t x) ((h.term_rk (t.inf u) x).congr' ?_)))
  filter_upwards [he] with d hd
  rw [PPTerm.eval, inf_eq_left.mpr hd]

theorem term_eq (t u : PPTerm V X) (x : ∀ {Y}, V Y → S.pred Y)
    (he : ∀ᶠ d in 𝓝[>] (0 : ℝ),
      t.eval (fun i => (p d).sp (x i)) = u.eval (fun i => (p d).sp (x i))) :
    t.eval (fun i => r (x i)) = u.eval (fun i => r (x i)) :=
  le_antisymm (h.term_le _ _ _ (he.mono fun _ e => e.le))
    (h.term_le _ _ _ (he.mono fun _ e => e.ge))

theorem rank (x : S.pred X) : rk (r x) = rk x := by
  have ht := h.term_rk (.var (V := S.pred) x) id
  simp only [PPTerm.eval, id_eq] at ht
  refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with d hd
  change 0 < d at hd
  rw [(h.good d).rk_sp, max_eq_left hd.le, mul_div_cancel_left₀ _ hd.ne']

theorem inc {Y : C} (f : Mor X Y) {y} (hi : S.map f x ≤ y) :
    S.map f (r x) ≤ r y :=
  h.term_le (.map f (.var x)) (.var y) (V := S.pred) id
    (Eventually.of_forall fun d => (h.good d).inc f hi)

def obs : Obs S.toRankPP S.toRankPP where
  sp := r
  scale := 1
  sp_top := h.fixed H.top
  sp_bot := h.fixed H.bot
  inc f _ _ := h.inc f
  nonneg := zero_le_one
  len x := (h.rank x).trans (one_mul _).symm

theorem dist_le (x y : S.pred X) : dist (r x) (r y) ≤ dist x y :=
  (h.obs.dist_sp_le ..).trans (one_mul _).le

theorem matches_iff : Matches p x y ↔ r x = r y :=
  ⟨fun g => h.unique (g.trans (h.matches' y)) (h.mem y),
   fun e => (h.matches' x).trans ((congrArg (Matches p y) e).mpr (h.matches' y)).symm⟩

end Tangent
end OAI.NumberTheory.Langlands.FundamentalCurve.WinRead
