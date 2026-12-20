module
public import OAI.NumberTheory.RankCircuits.Dynamo.Barrier
public import OAI.NumberTheory.RankCircuits.Dynamo.Subterm
public import OAI.NumberTheory.RankCircuits.Dynamo.Symmetry
public import OAI.NumberTheory.RankCircuits.Igneous.Numbers

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth ScaleSeq Igneous

/-- Microstep (duration per edge of ZOOM arc). -/
@[trop_unfold] def tick : ℝˢ := 1 / W ^ 20

/-- Initial ZOOM half-window. -/
abbrev spanN := powerN 0 21402

theorem span_tick : (spanN : ℝˢ) * tick = T := by
  have u : (spanN : ℝˢ) = U ^ 21402 := powerN_cast ..
  rw [u]
  unfold T tick W
  rw [show 21402 = 922 + 1024 * 20 from rfl, pow_add, pow_mul,
    ← mul_div_assoc, mul_one, mul_div_cancel_right₀ _ (by trop)]

@[trop_unfold] def spring : ℝˢ := tick ^ 2 / (2 * T)

def spanMax : ℕˢ := 2 * spanN
abbrev depthMax := Qbits 1
@[trop_unfold] def offsetMax : ℝˢ := W^2
@[trop_unfold] def wireMin : ℝˢ := 1/W

@[trop_trigger hnatCast]
theorem spanMax_cast : (spanMax : ℝˢ) = 2 * (spanN : ℝˢ) := by
  unfold spanMax; standardize; norm_cast
theorem spanMax_lb : 2 ≤ spanMax := by
  exact_mod_cast (show (2 : ℝˢ) ≤ spanMax by trop)
theorem wireMin_pos : 0 < wireMin := by trop

abbrev Site := Hy Spec.Site
abbrev Mode := Hy Spec.Mode
abbrev Gate := Hy Spec.Gate
abbrev Template := Hy Spec.Term

namespace Mode
@[internal] def ignite : Mode := ★(.ignite)
@[internal] def arc : Mode := ★(.arc)
@[internal] def mix : Mode := ★(.mix)
end Mode

@[internal] def inlet : Site := ★(Spec.Term.inlet)

namespace Gate

variable (g : Gate)
@[internal] def mode : Mode := ★(g.mode)
@[internal] def k : ℕˢ := ★(g.k)
@[internal] def mid : ℕˢ := ★(g.mid)
@[internal] def edge (j : ℕˢ) : ℝˢ := ★(g.edge j)
@[internal] def offset (j : ℕˢ) : ℝˢ := ★(g.offset j)
@[internal] def OK (C : ℝˢ) : Prop :=
  ★[B := spanMax, w := wireMin](g.OK B w C)

end Gate

@[internal] def pushIn (b : Hy Bool) (v : Site) : Site :=
  ★(Spec.Term.push b v)

namespace Template

@[internal] def leaf : Template := ★(Spec.Term.leaf)
@[internal] def fork (g : Gate) (x y : Template) : Template := ★(Spec.Term.fork g x y)

variable (e : Template)
@[internal] def shift (s : ℝˢ) : Template := ★(e.shift s)
@[internal] def OK (D : ℕˢ) (C : ℝˢ) : Prop :=
  ★[B := spanMax, w := wireMin](e.OK B w D C)
abbrev Good := e.OK depthMax offsetMax

@[internal] def On (v : Site) : Prop := ★(e.On v)
@[internal] def terminal : Site := ★(e.terminal)
@[internal] def root : Gate := ★(e.gate [])
@[internal] def along (j : ℕˢ) : Site := ★(e.along j)

@[internal] def mode (v : Site) : Mode := ★(e.mode v)
@[internal] def offset (v : Site) : ℝˢ := ★(e.offset v)
@[internal] def prev (v : Site) : Site := ★(e.prev v)
@[internal] def next (v : Site) : Site := ★(e.next v)
@[internal] def back (v : Site) : Site := ★(e.back v)
@[internal] def dist (r : ℝˢ) (v : Site) : Weights := ★(e.dist r v)
@[internal] def weight (r : ℝˢ) (v : Site) : ℝˢ := ★[D := depthMax](e.weight r D v)
@[internal] def barrier (v : Site) : ℝˢ :=
  ★[B := spanMax, D := depthMax](e.barrier B D v)

def wire (v : Site) : Pin → Site :=
  triple (e.prev v) (e.next v) (e.back v)

@[legal] theorem legal_wire : Legal wire := by unfold wire; legal

theorem inlet_off : ¬ e.On inlet := by standardize; exact e.inlet_off

variable {e} {D D' : ℕˢ} {C C' : ℝˢ}

theorem OK.mono (h : e.OK D C) (d : D ≤ D') (c : C ≤ C') : e.OK D' C' := by
  standardize with h d c
  exact h.mono d c

theorem OK.shift (h : e.OK D C) {s} (c : |s|+C ≤ C') : (e.shift s).OK D C' := by
  standardize with h c
  exact h.shift c

theorem leaf_ok (hc : 0 ≤ C) : leaf.OK D C := by
  have b := spanMax_lb
  have w : wireMin ≤ 1 := by trop
  standardize with b w hc
  exact Spec.Term.leaf_ok b w hc

theorem fork_ok {g : Gate} {x y : Template} (hg : g.OK C) (ng : g.mode ≠ .ignite)
    (hx : x.OK D C) (hy : y.OK D C) :
    (fork g x y).OK (D+1) C := by
  standardize with hg ng hx hy
  exact Spec.Term.fork_ok hg ng hx hy

namespace Good
variable (h : e.Good) {v : Site}
include h

theorem terminal_on : e.On e.terminal := by standardize with h; exact h.terminal_on

theorem offset (t : e.On v) : |e.offset v| ≤ offsetMax := by
  standardize with h t
  exact (h.bounds t).2.2.2

theorem ignite (t : e.On v) (m : e.mode v = .ignite) :
    e.prev v = inlet ∧ e.next v = inlet := by
  standardize with h t m
  exact h.ignite t m

theorem arcs (t : e.On v) (m : e.mode v ≠ .ignite) :
    e.On (e.prev v) ∧ e.On (e.next v) := by
  standardize with h t m
  exact h.arcs t m

theorem back (t : e.On v) : e.On (e.back v) := by
  have w := wireMin_pos
  standardize with h t w
  exact (h.feedback t w).1

end Good
end Template
end OAI.NumberTheory.RankCircuits.Dynamo
