module

public import OAI.NumberTheory.Transcendence.Schanuel.Shear.MatrixUnit
import OAI.NumberTheory.Transcendence.Tensor.Flat.Upgrade
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Cold bound for the whole switch

Use one tag, at the hot input site. After the sharp sum estimate,
transport the hubs out horizontally. Their baseline prices subtract.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Shear
open Tensor Tensor.Flat ExteriorCost PeriodRelations.Score Presentation ThermalPrice
open scoped Classical

open Filter Topology

section Packet
variable {X : Type}

def switch [DecidableEq X] (B : Matrix X X ℂ) : Matrix X (X × Bool) ℂ :=
  Matrix.of fun x z => if z.2 then B x z.1 else if x = z.1 then 1 else 0

lemma gram_switch [DecidableEq X] [Fintype X] (B : Matrix X X ℂ) :
    switch B * (switch B).conjTranspose = 1 + B * B.conjTranspose := by
  ext x y
  simp only [switch, Matrix.mul_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, Fintype.sum_bool, Matrix.of_apply, Finset.sum_add_distrib]
  rw [add_comm]
  congr 1
  simp [Matrix.one_apply]

lemma surj_switch [DecidableEq X] [Fintype X] (B : Matrix X X ℂ) :
    Surj (switch B) := by
  intro v
  refine ⟨fun z => if z.2 then 0 else v z.1, ?_⟩
  ext
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, switch]

@[implicit_reducible]
def packet [Fintype X] [Nonempty X] [DecidableEq X]
    (net : Layout ℝ X) (y : ℝ) (B : Matrix X X ℂ) : Gen X where
  portLayout := {port := X × Bool, net := net.prod (.atom y Bool)}
  mat := switch B
  surj := surj_switch B

end Packet

/-- Width of a Minkowski sum of two pairs. -/
lemma width_quad (a b c d : Plane) :
    width {a+c,a+d,b+c,b+d} = dist a b + dist c d := by
  have H : Cap.support {a+c,a+d,b+c,b+d} =
      fun g => Cap.support {a,b} g + Cap.support {c,d} g := by
    funext g
    rw [Cap.ins (by simp), Cap.ins (by simp), Cap.ins (by simp),
      Cap.ins (by simp), Cap.ins (by simp)]
    simp only [Cap.support_one, inner_add_left]
    rw [max_add, add_max, add_max, max_assoc]
  rw [← Cap.width_pair, ← Cap.width_pair]
  rw [Cap.width_eq, Cap.width_eq, Cap.width_eq, H,
    MeasureTheory.integral_add (Cap.integrable _) (Cap.integrable _), mul_add]

namespace Tune

variable (r : Tune)

def net : Layout ℝ (PairWord r.n) := (Layout.atom r.y _).prod (.atom r.z _)
def shore := r.coast.prod (.atom (wall r.y) Bool)
def stage := r.ocean.prod r.shore

def corners : Finset Plane := {r.hot, r.cold, wall r.y, wall r.z}

lemma corners_width : width r.corners = r.h + |r.y-r.z| := by
  let p := r.side.hub r.h
  have e (y) : p + wall y = loc (r.side.sign * r.h) y := by
    ext i
    fin_cases i <;> simp [p]
  have hw := width_quad p 0 (wall r.y) (wall r.z)
  rw [e, e, zero_add, zero_add, dist_wall] at hw
  have hd : dist p 0 = r.h := by
    dsimp [p]
    rw [← r.side.hub_zero, r.side.dist_hub, sub_zero, abs_of_pos r.h_pos]
  rw [hd] at hw
  exact hw

lemma depth_corner {v : Profile} (ht : v.Tight) :
    v.overhead r.corners ∈ Set.Icc r.h (4*r.h) := by
  rw [ht.overhead, corners_width]
  constructor
  · exact le_add_of_nonneg_right (abs_nonneg _)
  · have : 4 * r.k * r.t ≤ r.h :=
      calc
        _ ≤ 100 * r.k * r.t := by
          have := r.good.k_pos
          have := r.good.t_pos
          gcongr; norm_num
        _ ≤ _ := r.good.short
    linarith [r.gap, r.h_pos]

lemma stage_supp : r.stage.supp ⊆ r.corners := by
  unfold stage ocean shore coast pair
  refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
  · refine (Layout.supp_prod ..).trans (Set.union_subset
      ((Layout.supp_atom ..).trans ?_) ((Layout.supp_atom ..).trans ?_)) <;> simp [corners]
  · refine (Layout.supp_prod ..).trans (Set.union_subset
      ((Layout.supp_prod ..).trans (Set.union_subset
        ((Layout.supp_atom ..).trans ?_) ((Layout.supp_atom ..).trans ?_)))
      ((Layout.supp_atom ..).trans ?_)) <;> simp [corners]

def tag (z : Bool) : ℝ := if z then -r.s/2 else 0
def col (z : PairWord r.n × Bool) := r.mark z.1 + r.tag z.2
def row (x : PairWord r.n) := -r.mark x
def weightSum (z : PairWord r.n × PairWord r.n × Bool) := r.col z.2 + r.row z.1

lemma weightSum_apply (x y : PairWord r.n) (b : Bool) :
    r.weightSum (x,y,b) = r.spray (x,y) + r.tag b := by
  unfold weightSum row col spray
  abel

lemma weightSum_score : IsScore r.stage r.weightSum := by
  have hc : IsScore r.shore r.col :=
    (r.mark_is (L := r.coast) (p := wall r.y) fun _ _ e => e.1 rfl).prod
      (IsScore.atom _ _)
  exact ((r.mark_is (L := r.ocean) (p := r.hot) fun _ _ e => e.1 rfl).neg.prod hc).congr
    (fun _ => add_comm _ _)

/-- Cold packet, with shear coefficient c and arbitrary branch multiplier z. -/
@[implicit_reducible]
def shearPacket (c z : ℂ) := packet r.net r.y (z • r.wave r.n c)

lemma col_score (c z : ℂ) : IsScore (r.shearPacket c z).portLayout.net r.col := by
  have hm : IsScore r.net r.mark :=
    IsScore.of_at (a := r.y) fun _ _ e =>
      congrArg (fun f : QuartWord r.n => ∑ i, r.hit (f i)) (e.1 rfl)
  exact hm.prod (IsScore.atom _ _)

lemma shearPacket_bank (c z : ℂ) : (r.shearPacket c z).portLayout.bank = r.shore := by
  change (r.net.prod (Layout.atom r.y Bool)).map wall = r.shore
  rw [Layout.map_prod, net, Layout.map_prod, Layout.map_atom, Layout.map_atom,
    Layout.map_atom]
  rfl

lemma shearPacket_ne (c z : ℂ) : (r.shearPacket c z).mat ≠ 0 := by
  intro e
  let x : PairWord r.n := default
  have h : (r.shearPacket c z).mat x (x,false) = 0 := by rw [e]; rfl
  simp [shearPacket, packet, switch] at h

private def branch (b : Bool) (c z : ℂ) (x : PairWord r.n × PairWord r.n × Bool) : ℂ :=
  r.wave r.n c x.1 x.2.1 * if x.2.2 = b then z else 0

private lemma fee_branch (v : Profile) (b : Bool) (c z : ℂ)
    (hne : r.branch b c z ≠ 0) :
    fee v r.stage (r.branch b c z) r.weightSum ≤
      r.n * fee v r.spot (vec (r.shear c)) r.feeze + r.tag b := by
  rw [← fee_wave, ← fee_shift v _ (vec_ne (r.wave_ne _ _))]
  refine fee_of_rate_le hne
    (rate_pull_mul v (r.spray_score.add (IsScore.const _ _))
      (f := fun x => (x.1,x.2.1)) (fun _ _ _ e => ⟨e.1,e.2.1⟩)
      (m := fun x => if x.2.2 = b then z else 0) ?_ (fun _ => rfl) ?_)
  · exact Layout.At.pure (s := wall r.y) fun _ _ e =>
      congrArg (fun t => if t = b then z else 0) (e.2.2 rfl)
  · rintro ⟨x,y,t⟩ h
    have ht : t = b := by
      by_contra hn
      exact h (by simp [branch, hn])
    subst t
    exact (r.weightSum_apply ..).le

private def fork (c z : ℂ) (b : Bool) :=
  if b then r.branch true c z else r.branch false 0 1

private lemma sum_fork (c z : ℂ) : ∑ b, r.fork c z b = vec (r.shearPacket c z).mat := by
  funext ⟨x,y,b⟩
  cases b <;> simp [shearPacket, packet, switch, fork, branch, vec, OffDiagonal.wave_zero,
    Matrix.one_apply, mul_comm]

def tail := r.h * Real.exp (-r.s / (8*r.h))

lemma tail_pos : 0 < r.tail := mul_pos r.h_pos (Real.exp_pos _)

private lemma tail_bound (a : ℝ) {d : ℝ} (hd : d ∈ Set.Icc r.h (4*r.h)) :
    d * Real.log (Real.exp ((a + (r.h + -r.s/2))/d) + Real.exp (a/d)) ≤ a + 12*r.tail := by
  have hh := r.h_pos
  have dpos := hh.trans_le hd.1
  have hp : r.h / d ≤ 1 := (div_le_one dpos).mpr hd.1
  have hs : -r.s/2/d ≤ -r.s/(8*r.h) := by
    have := r.strike
    rw [div_div, neg_div, neg_div]
    gcongr -(r.s / ?_)
    linarith [hd.2]
  rw [add_div, Real.exp_add]
  rw [← mul_add_one, Real.log_mul (by positivity) (by positivity), Real.log_exp,
    mul_add, mul_div_cancel₀ _ dpos.ne']
  apply add_le_add_right
  have hm : Real.log (Real.exp ((r.h + -r.s/2)/d) + 1) ≤ 3 * Real.exp (-r.s/(8*r.h)) := by
    apply (Real.log_le_sub_one_of_pos (by positivity)).trans
    rw [add_sub_cancel_right, add_div, Real.exp_add]
    gcongr
    exact (Real.exp_le_exp.mpr hp).trans Real.exp_one_lt_three.le
  apply (mul_le_mul_of_nonneg_left hm dpos.le).trans
  apply (mul_le_mul_of_nonneg_right hd.2 (by positivity)).trans
  unfold tail; exact le_of_eq (by ring)

lemma stage_bound (mp : MidpointBound) {v : Profile} (ht : v.Tight) (hc : Conic v)
    (c z : ℂ) :
    fee v r.stage (vec (r.shearPacket c z).mat) r.weightSum ≤ r.n*r.base + 12*r.tail := by
  rw [← sum_fork]
  let cap (b : Bool) := if b then r.n*r.base + (r.h + -r.s/2) else r.n*r.base
  have hd := r.depth_corner ht
  apply le_trans (fee_sum_sharp (b := cap) r.weightSum_score r.stage_supp
    (r.h_pos.trans_le hd.1) (by rw [sum_fork]; exact vec_ne (r.shearPacket_ne c z)) ?_)
  · rw [Fintype.sum_bool]
    exact r.tail_bound _ hd
  · intro b hb
    cases b
    · apply (r.fee_branch v false 0 1 hb).trans
      rw [r.dormant ht]
      simp [tag,cap]
    · apply (r.fee_branch v true c z hb).trans
      change _ ≤ r.n*r.base + (r.h + r.tag true)
      rw [← add_assoc]
      apply add_le_add_left
      apply (mul_le_mul_of_nonneg_left (r.quick mp ht hc c) (Nat.cast_nonneg _)).trans
      rw [mul_add]
      exact add_le_add_right r.gets _

private lemma atom_pair (p : Plane) :
    Layout.atom p (PairWord r.n) = pair p p (QuartWord r.n) (BinaryWord r.n) := by
  refine Layout.ext fun a x y => ?_
  exact ⟨fun h => ⟨fun e => congrArg Prod.fst (h e), fun e => congrArg Prod.snd (h e)⟩,
    fun h e => Prod.ext (h.1 e) (h.2 e)⟩

private def transfer (R : ℝ) : ℝ :=
  dist (r.side.hub R) r.hot * Real.log (Fintype.card (QuartWord r.n)) +
  dist (r.side.hub R) r.cold * Real.log (Fintype.card (BinaryWord r.n))

private lemma feeding {v : Profile} (ht : v.Tight) (c z : ℂ) (R : ℝ) :
    fee v ((r.shearPacket c z).portLayout.scene (r.side.hub R) (PairWord r.n))
      (vec (r.shearPacket c z).mat) r.weightSum ≤
    r.transfer R + fee v r.stage (vec (r.shearPacket c z).mat) r.weightSum := by
  rw [PortLayout.scene, shearPacket_bank, atom_pair, transfer, ← fee_pair ht]
  conv_lhs => rw [← Matrix.one_mul (r.shearPacket c z).mat]
  apply fee_mat v (IsScore.zero _) r.weightSum_score
  · rw [Matrix.one_mul]
    exact r.shearPacket_ne c z
  · intro x y w h _
    simp [Matrix.one_apply] at h
    rw [h, Pi.zero_apply, zero_add]

private lemma transfer_lim :
    Tendsto (fun R => r.transfer R + r.n*r.base - R * Real.log (Fintype.card (PairWord r.n)))
      atTop (𝓝 0) := by
  have h := ((r.side.tends_hub_loc r.h r.y).mul_const (r.n * Real.log 4)).add
    ((r.side.tends_hub_loc r.h r.z).mul_const (r.n * Real.log 2))
  rw [zero_mul, zero_mul, add_zero] at h
  refine h.congr fun R => ?_
  rw [transfer, card_sun, card_moon, card_sea]
  simp only [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, base, hot, cold]
  rw [show (8 : ℝ) = 4 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  ring

/-- Cold price bound. -/
lemma switch_bound (mp : MidpointBound) {v : Profile} (ht : v.Tight) (hc : Conic v)
    (c z : ℂ) :
    (r.shearPacket c z).coldVolume v r.side r.col + (∑ x, r.row x) / Fintype.card (PairWord r.n) ≤
      12*r.tail := by
  have h := r.transfer_lim.add_const (12*r.tail)
  rw [zero_add] at h
  refine le_of_tendsto_of_tendsto'
    ((r.shearPacket c z).tendsto_coldVolume_hub ht (r.col_score c z) r.side r.row) h fun R => ?_
  apply (sub_le_sub_right (r.feeding ht c z R) _).trans
  linarith [r.stage_bound mp ht hc c z]

end Tune

end OAI.NumberTheory.Transcendence.Schanuel.Shear
