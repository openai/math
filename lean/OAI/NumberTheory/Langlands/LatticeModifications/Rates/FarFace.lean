module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.FaceDiscipline
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.RingDust

import OAI.Combinatorics.Langlands.GapSup
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.CAT0Ray
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.GaussianPair.Chernoff
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Facing outwards

The clearance certificate in radial pricing.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands

open scoped Ac
open EN Real _root_.Filter Topology

variable {K : LabelKit} {A : Lab K} {G : Geo K} {m : Micro} {B E : ℝ}

/-- Stand point for radial pricing. -/
def Radial.here (r : Radial G A) := interp 0 r.tip (1/2)

lemma Radial.forward (r : Radial G A) :
    dist r.here r.tip = dist 0 r.tip / 2 := by
  rw [here,dist_interp_right _ _ (by norm_num) (by norm_num)]
  ring

lemma Radial.backward (r : Radial G A) :
    dist r.here 0 = dist 0 r.tip / 2 := by
  rw [here,dist_interp_left _ _ (by norm_num) (by norm_num)]
  ring

lemma Radial.facing (r : Radial G A) (x : Echo G A) {t : ℝ} (ht : 0 < t) :
    dist (x.dir.ray r.here t) r.tip ≤ 3/2 * dist (x.point (2*t)) r.tip := by
  have ht2 : 0 ≤ 2*t := by positivity
  rw [← x.dir_ray ht2, two_mul, ← x.dir.ray_ray 0 ht.le ht.le]
  refine (dist_triangle ..).trans ((add_le_add (x.dir.ray_dist_le _ (x.dir.ray 0 t) t) le_rfl).trans ?_)
  rw [x.dir.ray_ray _ ht.le ht.le]
  have z := dist_interp_interp_le (0 : State G A) r.tip 0 (x.dir.ray 0 (t+t))
    (t:=1/2) (by norm_num) (by norm_num)
  have h := x.dir.interp_ray_div 0 ht.le (show t ≤ t+t by linarith)
  rw [show t/(t+t)=1/2 by field_simp; ring] at h
  rw [h,dist_self,dist_comm r.tip] at z
  unfold here
  linarith

private lemma exponent {t v a r p q c s u d e S D g : ℝ}
    (ht : 0 < t) (hv : 0 ≤ v) (ha : 0 ≤ a) (hr : 0 < r)
    (cond : g + (v^2 * e + a*v*(e-S+D) + a^2*D)/2 ≤ (v+a)*s - a*u/t)
    (cov : p + q - d ≤ 2*c) (hp : r*p/t^2 = e) (hq : r*q/t^2 = S)
    (hd : r*d/t^2 ≤ D) :
    let A := r*(v+a)/t
    let B := -(r*a/t)
    (A^2*p + B^2*q + 2*A*B*c)/2 - (A*(t*s)+B*u) ≤ -r*g := by
  subst e S
  dsimp only
  linear_combination (norm := (field_simp; ring_nf; exact le_rfl))
    r * cond + r * a * (v+a) / 2 * (hd + r/t^2 * cov)

/-- Width of radial rebates. -/
def Arcade.bend (a : Arcade m B) := a.u / B^3

theorem Arcade.bend_pos (a : Arcade m B) : 0 < a.bend :=
  div_pos a.pos (pow_pos a.cash.pos _)
positivity_by Arcade.bend _ using Arcade.bend_pos

lemma Echo.due_prior (x : Echo G A) {o y z : State G A} {t d : ℝ}
    (ht : 0 < t) (mid : interp o z (1/(1+t)) = y) (h : t*d ≤ x.due m y z) :
    d ≤ x.due m o y := by
  have k := x.dir.busemann_interp_le o o z (t:=1/(1+t)) (by positivity)
    (by exact div_le_self zero_le_one (by linarith))
  rw [mid,Tits.busemann_self,mul_zero,zero_add,one_div,le_inv_mul_iff₀ (by positivity)] at k
  apply le_of_mul_le_mul_left _ ht
  refine h.trans ?_
  unfold due beta
  linear_combination workerClock m * (k - x.dir.busemann_add o y z)

lemma Arcade.bend_slack (a : Arcade m B) : a.u/B^4 + a.tick ≤ a.bend / 4 := by
  growth unfold [tick,bend] [a.pos,a.riches]

namespace Radial
variable {x : Echo G A} {r : Radial G A} {a : Arcade m B}

lemma price_eq (r : Radial G A) (x : Echo G A) (m : Micro) (t : ℝ) :
    r.price m x t = x.due m 0 (interp 0 r.tip (t/2)) - t*r.rebate := rfl

lemma price_one (r : Radial G A) (x : Echo G A) (m : Micro) :
    r.price m x 1 = x.due m 0 r.here - r.rebate := by rw [price_eq,one_mul]; rfl

lemma Live.floor (h : r.Live m B a.u x) :
    0 ≤ r.price m x 1 + a.bend := by
  obtain ⟨t,ht,h1,h2,_⟩ := h
  rw [price_one,price_eq, ← x.due_add _ _ r.here (interp ..)] at h2
  have mid : interp 0 (interp 0 r.tip ((1+t)/2)) (1/(1+t)) = r.here := by
    rw [interp_interp_left _ _ (by positivity) (by linarith) (by positivity)
      (div_le_self zero_le_one (by linarith)),here]
    congr 1; field_simp
  have := x.due_prior (d := r.rebate - a.u/B^4) (m := m) ht mid (by linarith only [h2])
  rw [price_one]
  linarith only [this,a.bend_slack,a.tick_pos,a.bend_pos]

lemma Fits.reach {n : Net G A} (h : r.Fits n m B a.u E) :
    √(workerClock m) * (dist 0 r.tip / 2) ≤ a.u * B^10 := by
  growth [a.riches,a.pos,h.size,dist_nonneg (x:=0) (y:=r.tip),workerClock_pos m]

lemma Live.secants (h : r.Live m B a.u x) :
    ∃ t, 0 < t ∧ t ≤ 1 ∧
      t * (r.rebate - a.u/B^4) ≤ x.due m r.here (interp r.here r.tip t) ∧
      t * (-r.rebate - a.u/B^4) ≤ x.due m r.here (interp r.here 0 t) := by
  obtain ⟨t,ht,h1,h2,h3⟩ := h
  rw [price_one,price_eq, ← x.due_add _ _ r.here (interp ..)] at h2 h3
  have p := interp_interp 0 r.tip (s:=1/2) (by norm_num) (by norm_num) zero_le_one le_rfl ht.le h1
  have q := interp_interp 0 r.tip (s:=1/2) (by norm_num) (by norm_num) le_rfl zero_le_one ht.le h1
  rw [interp_one, ← here,show (1-t)*(1/2)+t*1=(1+t)/2 by ring] at p
  rw [interp_zero, ← here,show (1-t)*(1/2)+t*0=(1-t)/2 by ring] at q
  refine ⟨t,ht,h1,?_⟩
  rw [p,q]
  constructor <;> linarith

end Radial

variable [GenericKit.{0}] [VelocityKit.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] {F : RateAtlas K} {p : Nat.Primes}
  [BT.AptAPI.{0}] {q : Vocalist F p C}
  [ResidueKit.{0}] [Subsingleton (Eval C)] [TangentAPI.{0,0}] {D : FB C}

omit [VelocityKit] in
lemma panel_polar (hq : q.Valid) {o : State q.geo A}
    (d : Portrait (q.vocal.draw o) D) (x y : State q.geo A) :
    dist o x^2 + dist o y^2 - dist x y^2 ≤ 2 * (panel d x).pair (panel d y) := by
  have t := d.resid.good.first_variation (q.vocal.draw x) (q.vocal.draw y)
  have b : Tendsto (fun t : ℝ => dist x y^2 - dist o y^2 - (1-t)*dist o x^2)
      (𝓝[>] 0) (𝓝 (dist x y^2 - dist o y^2 - (1-0)*dist o x^2)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    apply Continuous.tendsto; fun_prop
  suffices -2 * (panel d x).pair (panel d y) ≤ dist x y^2-dist o y^2-(1-0)*dist o x^2 by linarith
  refine le_of_tendsto_of_tendsto t b ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with u hu
  rw [← hq.vocal.draw_interp,(hq.vocal.isometry _).dist_eq,(hq.vocal.isometry _).dist_eq,
    div_le_iff₀ hu.1]
  linarith [dist_interp_sq_le o x y hu.1.le hu.2]

lemma panel_face (hq : q.Valid) {o : State q.geo A}
    (d : Portrait (q.vocal.draw o) D) (x : Echo q.geo A) {t : ℝ} (ht : 0 < t) (v : ℝ) :
    d.face ((q.vox.score x).ge v) = (panel d (x.dir.ray o t)).ge (t*v) := by
  change d.face ((q.vocal.score x.dir).ge v) = _
  rw [panel, ← hq.vocal.ray,d.resid.good.ray _ ht.le,Score.ge_scale _ ht,
    mul_div_cancel_left₀ _ ht.ne',d.ge_velocity]

namespace Radial

variable {r : Radial q.geo A} {n : Net q.geo A} {a : Arcade m B}

theorem Fits.faces (hq : q.Valid) (hr : r.Fits n m B a.u E) (hn : n.Fits m E)
    (d : Portrait (q.vocal.draw r.here) D) :
    gap (d.face (fen q E n)) ((panel d r.tip).ge (r.rebate + a.bend)) ≤
      a.tiny * quota m (tag B E) := by
  rcases isEmpty_or_nonempty n.Idx with h | ⟨⟨i⟩⟩
  · rw [gap,d.rk_face,fen,Finset.univ_eq_empty,Finset.sup_empty,Sb.rk_bot]
    exact (sub_le_self _ (rk_nonneg _)).trans (by positivity)
  have single : fen q E n = pruning q.vox (n.ray i) E (n.loss i) := by
    refine le_antisymm (Finset.sup_le fun j _ => ?_) (fen_ge ..)
    rw [hr.single.allEq j i]
  obtain ⟨t,v,w,ht,hv,hw,g⟩ := hr.clear i
  refine le_trans ?_ (a.fog E)
  rw [single,pruning,panel_face hq _ _ ht]
  refine ((hq.vocal.pair_portrait d _ _).chernoff_gap _ _
    (show 0 ≤ workerClock m * (v+w)/t by positivity)
    (show -(workerClock m*w/t) ≤ 0 by simp; positivity)).trans ?_
  rw [netFog,exp_le_exp]
  have fog : -workerClock m * (E/2 + 1/B^10) ≤ -workerClock m * (E/2 + 1/B^20) := by
    apply mul_le_mul_of_nonpos_left (add_le_add_right ?_ _) (by simp; positivity)
    growth [a.riches]
  refine le_trans ?_ fog
  refine exponent ht hv hw (workerClock_pos m) g (panel_polar hq d _ _) ?_ ?_ ?_
  · rw [dist_comm,Tits.dist_ray_base _ _ ht.le,mul_pow, ← hn.energy i,
      ← Echo.speed_eq]
    field_simp
  · rw [r.forward]
    ring
  · apply div_le_div_of_nonneg_right _ (by positivity)
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg (r.facing _ ht) 2)
      (by positivity)).trans ?_
    exact le_of_eq (by ring)

end Radial

/-- Pricing protection on residue from a secant. -/
theorem Bond.wall {x : Echo q.geo A} {s : q.vox.cuts A} {L : ℝ} (h : Bond q m x L s)
    (hq : q.Valid) {a : Arcade m B} {o y : State q.geo A}
    (d : Portrait (q.vocal.draw o) D) {R t c : ℝ}
    (hR : a.Range R) (short : √(workerClock m) * dist o y ≤ a.u * R)
    (ht : 0 < t) (h1 : t ≤ 1)
    (price : t*(c+a.tick) ≤ x.due m o (interp o y t)) :
    gap (d.face s) ((panel d y).ge c) ≤ a.tip R * quota m L := by
  have k v (hv : Bias (x.stake m L).dir o y v) : c + a.tick ≤ v := by
    have := (hv.interp ht h1).le
    rw [← Stake.fee,x.stake_fee] at this
    exact le_of_mul_le_mul_left ((price.trans this).trans_eq (mul_comm ..)) ht
  refine ((x.stake m L).shield hq.studio d (h.cut hq) y _ _ k (a.tilt_pos hR).le).trans ?_
  rw [x.tax]
  exact a.bill hR dist_nonneg short

namespace Radial

open Combinatorics.Langlands

theorem Live.escape {r : Radial q.geo A} {n : Net q.geo A} {a : Arcade m B}
    {x : Echo q.geo A} (live : r.Live m B a.u x)
    (hq : q.Valid) (hr : r.Fits n m B a.u E) (hn : n.Fits m E) (hx : x.energy m = E)
    (d : Portrait (q.vocal.draw r.here) D) :
    rk (d.face (slip q B E x) ⊓ d.face (fen q E n)) +
      rk ((d.face (slip q B E x) ⊔ d.face (fen q E n)) ⊓
        (panel d 0).ge (-(r.rebate - a.bend/2))) ≤
      4 * (a.tiny * quota m (tag B E)) := by
  obtain ⟨t,ht,h1,hp,hm⟩ := live.secants
  have above := (slip_bond B hx).wall hq d (y:=r.tip) (c := r.rebate - a.bend/4)
    a.streets (r.forward.symm ▸ hr.reach) ht h1
    ((mul_le_mul_of_nonneg_left (by linarith only [a.bend_slack]) ht.le).trans hp)
  have below := (slip_bond B hx).wall hq d (y:=0) (c := -r.rebate - a.bend/4)
    a.streets (r.backward.symm ▸ hr.reach) ht h1
    ((mul_le_mul_of_nonneg_left (by linarith only [a.bend_slack]) ht.le).trans hm)
  have dis {u v : ℝ} (h : 0 < u+v) :
      Disjoint ((panel d 0).ge u) ((panel d r.tip).ge v) :=
    panel_disjoint hq.studio d (t:=1/2) (by norm_num) (by norm_num) rfl
      (by linarith)
  have b := hr.faces hq hn d
  have a1 := (gap_inf₂ ..).trans (add_le_add below b)
  have a2 := (gap_inf₂ ..).trans (add_le_add
    ((gap_sup₂_left ..).trans (add_le_add above ((gap_anti_right
      ((panel d r.tip).toScore.ge_antitone (by linarith [a.bend_pos])) _).trans b)))
    (gap_self ((panel d 0).ge (-(r.rebate-a.bend/2)))).le)
  rw [(dis (by linarith [a.bend_pos])).eq_bot,gap_eq,sup_bot_eq,Sb.rk_bot,sub_zero] at a1
  rw [(dis (by linarith [a.bend_pos])).symm.eq_bot,gap_eq,sup_bot_eq,Sb.rk_bot,sub_zero] at a2
  exact (add_le_add a1 a2).trans (le_of_eq (by ring))

end Radial
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
