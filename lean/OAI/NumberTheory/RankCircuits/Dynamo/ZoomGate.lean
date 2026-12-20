module
public import Mathlib.Analysis.Complex.ExponentialBounds
public import OAI.NumberTheory.RankCircuits.Dynamo.ZoomDial

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo.Zoom
open NSA Growth Tally Igneous ScaleSeq
set_option synthInstance.maxSize 4096

/-- Time offset for an arc position j relative to position r (arc goes
from hot to cold). -/
@[internal] def off (r j : ℕˢ) : ℝˢ := ((r:ℝˢ) - j)*tick

@[internal] def edge (j : ℕˢ) : ℝˢ := hexp (-(j:ℝˢ)/spanN)

theorem abs_off {r j} (a : r ≤ spanMax) (b : j ≤ spanMax) :
    |off r j| ≤ 2*T := by
  unfold off
  have c : (r:ℝˢ)-j ≤ spanMax := by xrtrop +cash
  have d : - (spanMax:ℝˢ) ≤ (r:ℝˢ)-j := by xrtrop +cash
  xrtrop [span_tick,(spanMax:ℝˢ)*tick]

theorem edge_antitone : Antitone edge := by
  have p : 0 < (spanN:ℝˢ) := by trop
  intro i j h
  standardize with p h
  gcongr

@[simp] theorem edge_zero : edge 0 = 1 := by standardize; simp

theorem edge_span : 1/10 ≤ edge spanMax := by
  have : -(spanMax:ℝˢ)/spanN = -2 := by xrtrop
  rw [edge,this]
  standardize
  -- bound
  push_cast
  rw [Real.exp_neg,show (2:ℝ)=1+1 by norm_num,Real.exp_add]
  cash [Real.exp_one_lt_three, Real.exp_pos 1]

@[internal] def posn (K r : ℕˢ) : ℕˢ := max 1 (min (K-1) r)

/-- Gate on a K-edge arc predicting at position r; clamp the terminal
position to an interior index. -/
@[internal] def arcGate (K r : ℕˢ) : Gate :=
  ★[u:=posn K r,n:=(spanN:ℝˢ),h:=tick](
    ⟨.arc,K,u,fun j => Real.exp (-(j:ℝ)/n),fun j => ((r:ℝ)-j)*h⟩)

@[internal] def mixGate (p : ℝˢ) : Gate := ★(Spec.Gate.mix p)

/-- Weighted chord (p on y). -/
@[internal] def blend (p : ℝˢ) (x y : Template) :=
  Template.fork (mixGate p) x y

/-- Arc on the curve x; both inputs are evaluations of x, at the endpoint clocks. -/
@[internal] def arc (K r : ℕˢ) (x : Template) :=
  Template.fork (arcGate K r) (x.shift (off r 0)) (x.shift (off r K))

open Classical in
@[internal] def pred (K r : ℕˢ) (x : Template) :=
  if 0 < r ∧ r < K then arc K r x else x

@[internal] def Size (K : ℕˢ) := 2 ≤ K ∧ K ≤ spanMax

@[internal] def Ready (n : ℕˢ) (x : Template) :=
  x.OK n (((n:ℝˢ)+1)*W)

variable {n K r : ℕˢ} {x y : Template}

theorem arcGate_ok (s : Size K) (hr : r ≤ K) {c} (hc : 2*T ≤ c) :
    (arcGate K r).OK c := by
  obtain ⟨l,h⟩ := s
  have b : ∀ j, 1 ≤ j → j < K → wireMin ≤ edge j ∧
      edge j ≤ edge (j-1) ∧ edge (j-1) ≤ 1 ∧ |off r j| ≤ c := by
    intro j _ g
    refine ⟨le_trans (le_trans (by trop) edge_span) (edge_antitone (g.le.trans h)),
      edge_antitone (by xrtrop +cash), ?_,
      (abs_off (hr.trans h) (g.le.trans h)).trans hc⟩
    rw [← edge_zero]; exact edge_antitone (by xrtrop +cash)
  have p : 1 ≤ posn K r ∧ posn K r < K := by xrtrop +cash unfold [posn]
  standardize with p h b
  exact ⟨p.1,p.2,h,b,by simp⟩

theorem Ready.mono {m} (h : Ready n x) (le : n ≤ m) : Ready m x :=
  Template.OK.mono h le (by xrtrop +cash)

theorem Ready.good (h : Ready n x) (le : n ≤ depthMax) : x.Good :=
  Template.OK.mono h le (by xrtrop +cash)

theorem Ready.blend (h : Ready n x) (g : Ready n y) {p}
    (hp : wireMin ≤ p ∧ p ≤ 1/2) : Ready (n+1) (Zoom.blend p x y) := by
  refine Template.fork_ok ?_ ?_ (Template.OK.mono h le_rfl (by xrtrop +cash))
    (Template.OK.mono g le_rfl (by xrtrop +cash))
  · have b := spanMax_lb
    have w := wireMin_pos.le
    have a : 0 ≤ (((n+1:ℕˢ):ℝˢ)+1)*W := by xrtrop +cash
    standardize with b w a hp
    exact Spec.Gate.mix_ok b w hp.1 hp.2 a
  standardize; simp [Spec.Gate.mix]

private theorem off_budget (n : ℕˢ) {j} (a : r ≤ spanMax) (b : j ≤ spanMax) :
    |off r j| + ((n:ℝˢ)+1)*W ≤ (((n+1:ℕˢ):ℝˢ)+1)*W := by
  xrtrop +cash [abs_off a b]

theorem Ready.arc (h : Ready n x) (s : Size K) (hr : r ≤ K) :
    Ready (n+1) (Zoom.arc K r x) := by
  have a := hr.trans s.2
  refine Template.fork_ok (arcGate_ok s hr (by xrtrop +cash)) ?_
    (Template.OK.shift h (off_budget n a (by xrtrop +cash)))
    (Template.OK.shift h (off_budget n a s.2))
  standardize; simp

theorem Ready.shift (h : Ready n x) (a : r ≤ spanMax) {j} (b : j ≤ spanMax) :
    Ready (n+1) (x.shift (off r j)) :=
  (Template.OK.shift h (off_budget n a b)).mono (by xrtrop +cash) le_rfl

theorem Ready.pred (h : Ready n x) (s : Size K) (r) :
    Ready (n+1) (Zoom.pred K r x) := by
  unfold Zoom.pred
  split
  · exact h.arc s (by xrtrop +cash)
  exact h.mono (by xrtrop +cash)

end OAI.NumberTheory.RankCircuits.Dynamo.Zoom
