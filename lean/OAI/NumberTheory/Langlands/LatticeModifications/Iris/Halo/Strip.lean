module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo.Split
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo.Cirquee

/-!
# Strip setup

We score the pulse lower bound in a slot. `pane` is lamp clipped to a
mask, `drop` is a competing cut (buffered mask), `tall` compares pane
to the actual endcap. All three use an auxiliary sweep depth N,
chosen late so the same pane can serve adjacent slots.
-/

set_option backward.isDefEq.lazyProjDelta false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
open Filter
open scoped Ac Topology

variable {I : Type} {d : Desk I}

variable {Z M : Type} [GeneralizedBooleanAlgebra M] {g : Country Z M} {l : LiftSeed Z M d}
variable [Rich l.V] [Rich l.Y] [Rich l.Ym]
variable (e : Play g l)
set_option linter.unusedSectionVars false

theorem ray_cap {R : Country.Ray Z} {H} (hh : ∀ z, R.h z ∈ Set.Icc 0 H)
    (hq : ∀ z, R.q z ∈ Set.Icc 0 H) (z) : R.fee z ≤ 2*H :=
  (add_le_add (hh z).2 (hq z).2).trans_eq (two_mul _).symm

namespace Play

include e in
theorem beyond : l.a < l.J := lt_add_of_pos_right _ (div_pos e.valid.W_pos e.valid.T_pos)

include e in
theorem beyond_eq : (l.J - l.a) * l.T = l.W := by
  rw [LiftSeed.J,add_sub_cancel_left,div_mul_cancel₀ _ e.valid.T_pos.ne']

def net (H : ℝ) := (1-2*H) * g.gross e.x - H

/-- A filter on sweep depths, refining atTop, with stencil availability. -/
def depths : Filter ℝ := e.ready.deep.choose

instance : e.depths.NeBot := e.ready.deep.choose_spec.1

theorem deep : e.depths ≤ atTop := e.ready.deep.choose_spec.2.1

variable (P : M → (l.V*l.Y).Cut) (F : Cord d) [Rich F]
    (G : (e.X*F).Cut) (N : ℝ)

def pane (v : ℝ) (c : M) :=
  e.lamp F P G c ⊓ curtain F (buy e.r (g.mark c v N))

def drop (v : ℝ) (c : M) :=
  curtain F (buy e.r (g.mark c v N) ⊔ lag ((l.J-v)*l.T) ⊤)

def tall (v : ℝ) (c : M) := toll (e.pane P F G N v c) (e.endcap F c)

theorem shorter {u v} (hu : 0 ≤ u) (hle : u ≤ v) (hN : 0 ≤ N) (c) :
    e.pane P F G N v c ≤ e.pane P F G N u c :=
  inf_le_inf le_rfl (curtain_le _ (dear e.ready.pair.toGood
    (fair_mark g c hu hN) (fair_mark g c (hu.trans hle) hN) (by
      intro j; unfold Country.mark badge
      split
      · exact mul_le_mul_of_nonneg_right hle hN
      · exact le_rfl)))

theorem slope {u v} (hu : 0 ≤ u) (hle : u ≤ v) (hN : 0 ≤ N) (c) :
    toll (e.pane P F G N u c) (e.drop F N v c) ≤
      (e.tall P F G N u c - e.tall P F G N v c) +
        toll (e.endcap F c) (e.drop F N v c) := by
  have a := split_sup (e.pane P F G N u c) (e.pane P F G N v c) (e.endcap F c)
  rw [sup_eq_left.mpr (e.shorter P F G N hu hle hN c)] at a
  unfold tall
  rw [a,add_sub_cancel_right]
  apply (tri ..).trans (add_le_add le_rfl _)
  rw [split_sup]
  refine add_le_of_nonpos_left (zero_toll.mpr (le_sup_of_le_right ?_)).le
  exact inf_le_of_right_le (curtain_le _ le_sup_left)

def leak (v : ℝ) (c : M) :=
  toll (buy e.r (g.mark c l.J l.T)) (buy e.r (g.mark c v N) ⊔ lag ((l.J-v)*l.T) ⊤)

theorem seep (Ω : M) (hN : l.T ≤ N) {v} (hv : 0 < v) (hva : v ≤ l.a)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ π : Finpartition Ω in atBot, ∑ c ∈ π.parts, e.leak N v c ≤ d.bill ε := by
  have s := e.ready.sweeps hv (hva.trans_lt e.beyond) le_rfl e.valid.T_pos hN Ω ε he
  have flag (c u t) : g.flag 0 c u t = g.mark c u t := funext fun _ => zero_add _
  simp only [←posted,post_sup,lag_post,Tariff.flag,flag,Tariff.lane] at s
  have free : post _ (e.r.pay (fun z => (0 : Fee Z) z.1)) = ⊤ :=
    bought e.ready.pair.toGood
  rw [free] at s
  exact s

end Play

structure Strip (e : Play g l) where
  Ω : M
  s : ℝ
  H : ℝ
  D : ℝ
  lo : ℝ
  u : ℝ
  hi : ℝ
  R : Country.Ray Z
  shine : g.Shines R Ω H e.x l.v l.y lo u s H
  sp : 0 < s
  hp : 0 < H
  dp : 0 ≤ D
  low : 0 < lo
  high : u < hi
  high_le : hi ≤ l.a
  margin : 3*H + D + (hi-lo)*l.T ≤ l.W

namespace Strip

variable {e} (r : Strip e)

def A := (l.a - r.lo)*l.T

abbrev w := r.R.w r.u

theorem wp : 0 < r.w := wpos r.shine
theorem Lp : 0 < r.R.L := r.low.trans r.shine.L_in.1
theorem up : 0 < r.u := r.Lp.trans r.shine.L_in.2

theorem lo_u : r.lo < r.u := r.shine.L_in.1.trans r.shine.L_in.2
theorem lo_hi : r.lo < r.hi := r.lo_u.trans r.high
theorem u_a : r.u < l.a := r.high.trans_le r.high_le
theorem lo_a : r.lo < l.a := r.lo_u.trans r.u_a
theorem Ap : 0 < r.A := mul_pos (sub_pos.mpr r.lo_a) e.valid.T_pos

theorem h : Fair r.R.h := fair_h r.shine
theorem q : Fair r.R.q := fair_q r.shine
theorem fee : Fair r.R.fee := fair_add r.h r.q
theorem cap : ∀ z, r.R.fee z ≤ 2*r.H :=
  ray_cap r.shine.h_range r.shine.q_range

theorem admits : l.Admits g r.R.q := ⟨r.q,r.shine.q_paid⟩

structure Enough (N : ℝ) : Prop where
  t : r.R.t ≤ N
  D : r.R.D ≤ N
  T : l.T ≤ N
  boost : r.A + r.D + 2*r.H ≤ (r.hi-r.u)*N

theorem enough : ∀ᶠ N in e.depths, r.Enough N := by
  apply e.deep
  filter_upwards [eventually_ge_atTop r.R.t,eventually_ge_atTop r.R.D,eventually_ge_atTop l.T,
    eventually_ge_atTop ((r.A+r.D+2*r.H)/(r.hi-r.u))] with N h i j k
  exact ⟨h,i,j, (div_le_iff₀' (sub_pos.mpr r.high)).mp k⟩

variable (P : M → (l.V*l.Y).Cut) (F : Cord d) [Rich F]
    (G : (e.X*F).Cut) (N : ℝ)

def lane := curtain F (buy e.r (first r.R.fee))

def flag (c : M) := curtain F (buy e.r (g.flag r.R.fee c r.u r.R.t))

def set (z : ℝ) (c : M) :=
  r.lane F ⊓ lift (r.A+z) (e.pane P F G N r.lo c)

theorem stencil (n : r.Enough N) (c : M) {z} (hz : 0 ≤ z) (hzD : z ≤ r.A+r.D) :
    r.lane F ⊓ lift z (e.drop F N r.hi c) ≤ r.flag F c := by
  have hn := e.valid.T_pos.le.trans n.T
  apply ((rich_fee e.ready.pair.toGood
    (fair_flag g r.fee c r.up.le r.shine.t_pos.le)).curtain F).reflect hz
  rw [←curtain_lag]
  have wp : 0 ≤ (l.J-r.hi)*l.T :=
    mul_nonneg (sub_nonneg.mpr (r.high_le.trans e.beyond.le)) e.valid.T_pos.le
  have budget : z + 2*r.H + r.u*r.R.t ≤ (l.J-r.hi)*l.T := by
    unfold A at hzD
    linarith only [hzD,e.beyond_eq,r.margin,
      show r.u * r.R.t ≤ r.H from r.shine.w_small]
  apply le_trans _ (curtain_le F (buffer e.ready.pair.toGood r.fee r.cap c
    r.up.le (r.up.trans r.high).le r.shine.t_pos.le hn hz wp budget
    ((add_le_add hzD le_rfl).trans n.boost)
    (e.ready.falls_paid r.h r.shine.h_paid r.admits c r.up r.u_a.le r.shine.t_pos n.t)))
  rw [curtain_inf,curtain_lag]
  exact le_inf ((lag_gc ..).mpr inf_le_right) (lag_le inf_le_left)

def score (π : Finpartition r.Ω) (w : ℝ) :=
  ∑ c ∈ π.parts, toll (lag w (e.pane P F G N r.lo c)) (e.drop F N r.hi c)

theorem score_step (n : r.Enough N) (π : Finpartition r.Ω)
    {z w} (hz : 0 ≤ z) (hw : 0 ≤ w) (h : z+w ≤ r.D) :
    ∑ c ∈ π.parts, coin r.R.b (r.set P F G N z c) (r.flag F c) ≤
      r.score P F G N π w - r.score P F G N π (w+r.R.b) := by
  rw [score,score,←Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro c _
  have t := add_nonneg r.Ap.le hz
  rw [lag_add hw r.shine.b_pos.le]
  change _ ≤ coin r.R.b (lag w (e.pane P F G N r.lo c)) (e.drop F N r.hi c)
  apply le_trans _ (coin_lower _ (lag_le (t := w)
    ((lag_gc (t := r.A+z) ..).mpr (show r.set P F G N z c ≤ _ from inf_le_right))) _)
  rw [←lag_add t hw, coin_slide r.shine.b_pos.le (add_nonneg t hw),
    ←coin_mask r.R.b (r.set ..) (lift ..)]
  apply coin_upper
  exact (inf_le_inf inf_le_left le_rfl).trans
    (r.stencil F N n c (add_nonneg t hw) (by linarith only [h]))

end Strip

end OAI.NumberTheory.Langlands.LatticeModifications.Iris.Halo
