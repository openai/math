module
public import OAI.NumberTheory.RankCircuits.Dynamo.Sequential

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

namespace Template

theorem root_fork (a x y) : (fork a x y).root = a := by standardize; rfl

theorem Good.knot {e : Template} (h : e.Good) {a} (eq : e.root = a)
    {j} (lo : 1 ≤ j) (hi : j < a.k) :
    e.On (e.along j) ∧
    e.mode (e.along j) = a.mode ∧ e.offset (e.along j) = a.offset j ∧
    e.prev (e.along j) = e.along (j-1) ∧ e.next (e.along j) = e.along (j+1) ∧
    (e.dist 0 (e.along j)).b = a.edge j / (a.edge (j-1) + a.edge j) := by
  have w := wireMin_pos
  standardize with h eq lo hi w
  exact h.knot w eq j lo hi

end Template
end OAI.NumberTheory.RankCircuits.Dynamo

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

open Zoom

variable (f : Fuel) (X : V.Pt) {e : Template}

theorem knot (h : e.Good) {a} (eq : e.root = a)
    {j} (lo : 1 ≤ j) (hi : j < a.k)
    {p} (hp : a.edge j / (a.edge (j-1) + a.edge j) = p) (pb : 0 ≤ p ∧ p ≤ 1)
    (Y : V.Pt) :
    D.path e f X j =
      (D.cost (e.tag 0 f (e.along j))).prox (.two p pb)
        (triple (D.path e f X (j-1)) (D.path e f X (j+1)) Y) := by
  obtain ⟨t,_,_,s,r,b⟩ := h.knot eq lo hi
  have c := (h.no_feed t).1
  rw [path,D.run_on _ _ h damp_zero t,← Weights.to_two _ c (b.trans hp)]
  apply Weights.pin_irrel _ _ c <;> simp [path,Template.wire,s,r]

theorem out_leaf : D.out .leaf f X = D.spark f X := by
  have h : Template.leaf.Good := Template.leaf_ok (by trop)
  have t := h.terminal_on
  have m : Template.leaf.mode Template.leaf.terminal = .ignite := by standardize; rfl
  have tag : Template.leaf.tag 0 f Template.leaf.terminal = .burn f 1 := by
    rw [Template.tag,m,ite_eq_right (by standardize; simp),h.scale_zero t,
      Template.power_ignite m,Template.fuel,
      show Template.leaf.offset Template.leaf.terminal = 0 by standardize; rfl,
      Fuel.shift_zero]
  rw [out,D.run_on _ _ h damp_zero t,tag,D.cost_burn_one,spark,
    ← Weights.uniform (Template.leaf.dist 0 Template.leaf.terminal)]
  obtain ⟨p,q⟩ := h.ignite t m
  apply Weights.pin_irrel _ _ (h.no_feed t).1 <;> simp [Template.wire,p,q]

theorem out_blend {x y : Template} {p}
    (hx : x.Good) (hy : y.Good) (g : (blend p x y).Good)
    (pb : 0 ≤ p ∧ p ≤ 1) :
    D.out (blend p x y) f X = (D.out x f X).seg (D.out y f X) (ρ p) := by
  unfold blend at *
  have lo : 1 ≤ (1:ℕˢ) := le_rfl
  have hi : 1 < (mixGate p).k := by standardize; exact Nat.succ_lt_succ (by decide)
  have eq := Template.root_fork (mixGate p) x y
  have m := (g.knot eq lo hi).2.1
  rw [show (mixGate p).mode = .mix by standardize; rfl] at m
  obtain ⟨l,r⟩ := D.path_ends f X hx hy g (by standardize; simp [Spec.Gate.mix])
  rw [← D.path_center f X g, eq, show (mixGate p).mid = 1 by standardize; rfl,
    D.knot f X g eq lo hi _ pb X, tsub_self, show 1+1 = (mixGate p).k by standardize; rfl,
    l,r,Template.tag,ite_eq_left m,D.cost_idle,Loss.zero_two]
  · rfl
  standardize; simp [Spec.Gate.mix]

end OAI.NumberTheory.RankCircuits.Harp.Instrument
