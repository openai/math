module

public import OAI.NumberTheory.Langlands.ScoreAlgebra

public import OAI.Optimization.Langlands.Thermal.Budget

/-!
# Neighboring-scale predictor inequalities
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators
universe u

namespace OAI.Optimization.Langlands.Thermal

open NumberTheory.Langlands Probability.Langlands

variable {C : Climate}
variable {P : Probe C} {W : Lens C} {c d : ℝ} {T T' : Score P.L}

namespace Pulse

variable (s : Pulse P W)

theorem red_larger (hc : 0 < c) (cd : c ≤ d) (h : T.Bounded) (x) :
    c * (s.red c T x - s.Pair T x) ≤ d * (s.red d T x - s.Pair T x) := by
  have hd := hc.trans_le cd
  have lim : Tendsto (fun t : ℝ => (1-t)*(c * (s.red c T x - s.Pair T x))) (𝓝[>] 0)
      (𝓝 (c * (s.red c T x - s.Pair T x))) := by
    have l : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using (l.const_sub 1
      |>.mul_const (c * (s.red c T x - s.Pair T x)))
  refine le_of_tendsto lim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  have ht0 := ht.1
  have ht1 := (sub_pos.mpr ht.2).le
  let k := (d-(1-t)*c)/t
  have hk : 0 ≤ k := div_nonneg (by linarith [mul_pos ht0 hc]) ht0.le
  have e : (1-t)*c + t*k = d := by
    dsimp [k]
    field_simp
    ring
  have conc := s.concave none (h.scale c) (h.scale k) ht1 ht0.le (by ring) x
  rw [T.scale_scale hc.le ht1, T.scale_scale hk ht0.le,
    ← T.scale_add (mul_nonneg ht1 hc.le) (mul_nonneg ht0.le hk), e,
    ← s.rescale hc _ h, ← s.rescale hd _ h] at conc
  have f : k * s.Pair T x ≤ s.p 1 none (T.scale k) x := by
    simpa only [Pair, RankHom.mapScore_scale, Score.scale_pair _ _ hk] using
      s.root_floor zero_lt_one (h.scale k) x
  unfold red
  linarith [mul_le_mul_of_nonneg_left f ht0.le, congrArg (· * s.Pair T x) e]

theorem slack_mono (hc : 0 < c) (cd : c ≤ d) (h : T.Bounded) {x} (hx : s.h x ≠ ⊤) :
    s.slack d T x ≤ s.slack c T x := by
  have hd := hc.trans_le cd
  apply le_of_mul_le_mul_left _ hd
  apply le_trans _ (mul_le_mul_of_nonneg_right cd (s.slack_nn hc h hx))
  unfold slack
  have e : c * s.bill c x = d * s.bill d x := by unfold bill; field_simp
  linarith [mul_le_mul_of_nonneg_left (s.red_larger hc cd h x) C.θpos.le]

end Pulse

/-- Outgoing signals to pair with root P.G none. -/
structure Tail (P : Probe C) where
  B : C.Index → Score P.L
  range (i) : (B i).InRange (-P.b) P.b
  mean (i) : (B i).mean = 0

def Probe.root (P : Probe C) := P.G none

def Probe.tail (P : Probe C) : Tail P := ⟨_, fun i => P.range (some i), fun _ => P.centered _⟩

namespace Tail

variable (B : Tail P)

theorem bounded (i) : (B.B i).Bounded := (B.range i).bounded

def legs : Legs C P.L where
  X | none => P.root | some i => B.B i
  bounded | none => P.bounded none | some i => B.bounded i

theorem legs_base : P.tail.legs = P.legs := by ext l; cases l <;> rfl

/-- One contraction towards root. -/
def inwards : Tail P where
  B i := (P.G none).scale C.θ + (B.B i).scale C.r
  range i := by
    have h := ((P.range none).scale C.θpos.le).add ((B.range i).scale C.rpos.le)
    simpa only [C.blend] using h
  mean i := by
    rw [Score.mean_add (((P.bounded none).scale _).l2.l1) (((B.bounded i).scale _).l2.l1),
      Score.mean_scale _ C.θpos.le, Score.mean_scale _ C.rpos.le, P.centered, B.mean]
    ring

def call (W : Lens C) (z) := W.v.av (fun i => callPayoff (B.B i).law z)

end Tail

namespace Pulse

variable (s : Pulse P W)

theorem shift (hc : 0 < c) (hd : 0 < d) (cd : d * C.r < c) (B : Tail P) (x) :
    C.θ * s.Pair P.root x + C.r * s.blue c B.B x ≤ s.blue d B.inwards.B x := by
  let t := d*C.r/c
  have ht : 0 ≤ t := div_nonneg (mul_nonneg hd.le C.rpos.le) hc.le
  have et : t*c = d*C.r := div_mul_cancel₀ _ hc.ne'
  have ht' : 0 < 1-t := sub_pos.mpr ((div_lt_one hc).mpr cd)
  let k := d*C.θ/(1-t)
  have hk : 0 ≤ k := div_nonneg (mul_nonneg hd.le C.θpos.le) ht'.le
  have ek : (1-t)*k = d*C.θ := mul_div_cancel₀ _ ht'.ne'
  let F := P.root.scale k
  have hF := (P.bounded none).scale k
  have each (i) :
      (1-t) * s.p 1 (some i) F x + (d*C.r) * s.p c (some i) (B.B i) x ≤
        d * s.p d (some i) (B.inwards.B i) x := by
    rw [← et, mul_assoc t, s.rescale hc _ (B.bounded i), s.rescale hd _ (B.inwards.bounded i)]
    apply (s.concave (some i) hF ((B.bounded i).scale c) ht'.le ht (by ring) x).trans_eq
    dsimp [Tail.inwards]
    rw [Score.add_scale, Score.scale_scale _ hk ht'.le, ek, Score.scale_scale _ hc.le ht, et,
      Score.scale_scale _ C.θpos.le hd.le, Score.scale_scale _ C.rpos.le hd.le]
  have e := av_mono each
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect,
      ← Finset.mul_expect] at e
  have f := s.average_floor zero_lt_one hF x
  rw [RankHom.mapScore_scale, Score.scale_pair _ _ hk] at f
  apply le_of_mul_le_mul_left _ hd
  rw [mul_add, ← mul_assoc, ← mul_assoc d C.r, ← ek, mul_assoc (1-t)]
  exact (add_le_add (mul_le_mul_of_nonneg_left f ht'.le) le_rfl).trans e

theorem value_slack (c : ℝ) (B : Tail P) (x) :
    s.value c B.legs x =
      C.θ * s.Pair P.root x + C.r * s.blue c B.B x - s.slack c P.root x := by
  simp only [value, Tail.legs, slack]
  ring

def read (c : ℝ) (B : Tail P) := s.S c B.legs

theorem read_mean (hc : 0 < c) (B) : (s.read c B).mean = 0 := by
  simp only [read, s.S_mean hc, Tail.legs, Probe.root, P.centered, B.mean, Votes.const]
  ring

theorem read_cost (hc : 0 < c) (B z) :
    s.slack c P.root ((s.read c B).ge z) + callPayoff (s.read c B).law z ≤
      s.blue c B.inwards.B ((s.read c B).ge z) - z * rk ((s.read c B).ge z) := by
  have cd : c * C.r < c := mul_lt_of_lt_one_right hc C.rone
  unfold read
  rw [← s.strike hc, s.value_slack]
  linarith [s.shift hc hc cd B ((s.S c B.legs).ge z)]

theorem read_loss (hc : 0 < c) (B z) :
    s.slack c P.root ((s.read c B).ge z) + callPayoff (s.read c B).law z ≤
      B.inwards.call W z :=
  (s.read_cost hc B z).trans (s.blue_ceiling hc B.inwards.bounded _ _)

theorem call_le (hc : 0 < c) (B z) : callPayoff (s.read c B).law z ≤ B.inwards.call W z :=
  (le_add_of_nonneg_left (s.slack_nn hc (P.bounded none) (s.affordable hc B.legs z))).trans
    (s.read_loss hc B z)

/-- At levels of the predictor, compare to a second predictor
using contracted outgoing targets, possibly at a different scale. -/
theorem neighbor (hc : 0 < c) (cd : c ≤ d) (near : d * C.r < c) (B z) :
    let R := s.read c B
    let U := s.read d B.inwards
    let x := R.ge z
    C.θ * s.Pair P.root x + C.r * R.pair (.ind x)
     - C.θ * (B.inwards.call W z - callPayoff R.law z)
      ≤ U.pair (.ind x) := by
  intro R U x
  have hd := hc.trans_le cd
  have hx : s.h x ≠ ⊤ := s.affordable hc _ _
  have eq : R.pair (.ind x) = s.value c B.legs x := by
    unfold x R read
    rw [Score.pair_ind_ge (s.D c B.legs).hn_l1, ← s.strike hc]
    ring
  refine le_trans ?_ (s.major hd B.inwards.legs hx)
  rw [eq, s.value_slack, s.value_slack]
  have e : s.slack c P.root x ≤ B.inwards.call W z - callPayoff R.law z :=
    le_sub_iff_add_le.mpr (s.read_loss hc B z)
  have k : s.slack d P.root x ≤ s.slack c P.root x :=
    s.slack_mono hc cd (P.bounded none) hx
  linarith [mul_le_mul_of_nonneg_left e C.θpos.le, C.blend (s.slack c P.root x),
    mul_le_mul_of_nonneg_left (s.shift hc hd near B x) C.rpos.le]

end Pulse
end OAI.Optimization.Langlands.Thermal

