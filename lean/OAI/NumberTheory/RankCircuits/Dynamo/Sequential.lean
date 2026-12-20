module
public import OAI.NumberTheory.RankCircuits.Dynamo.Session

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Dynamo
open NSA Growth Tally Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

namespace Weights
variable (w : Weights)

theorem pin_irrel {g : Scale} {A : Arena g} [A.BoxCompact] {V : A.Obj} (L : Loss V)
    {X Y} (wc : w.c = 0) (xa : X .a = Y .a) (xb : X .b = Y .b) :
    L.prox w X = L.prox w Y := by
  have h := (L.stable w).d X Y
  simp [E,wc,xa,xb] at h
  exact (Pt.d_eq_zero ..).mp (h.antisymm (Pt.d_nonneg ..))

theorem to_two (wc : w.c = 0) {p} (b : w.b = p) (h) :
    w = two p h := by
  have a : w.a = 1-p := by trop
  standardize with a b wc h
  cases w
  simp_all

theorem uniform {g : Scale} {A : Arena g} [A.BoxCompact] {V : A.Obj} (L : Loss V)
    (X : V.Pt) :
    L.prox w (fun _ => X) = L.prox .unary (fun _ => X) := by
  apply Loss.prox_eq
  simpa only [fid_diag] using L.prox_le .unary (fun _ => X) (L.prox w (fun _ => X))

end Weights
end OAI.NumberTheory.RankCircuits.Dynamo

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

variable (e : Template) (f : Fuel) (X : V.Pt)

/-- Terminal output. -/
def out := D.run e 0 f X e.terminal

/-- Values on the root gate. -/
def path (j : ℕˢ) := D.run e 0 f X (e.along j)

@[legal] theorem legal_out : Legal (@out A _ E V) := by unfold out; legal
@[legal] theorem legal_path : Legal (@path A _ E V) := by unfold path; legal

variable {e} {x : Template}

private theorem restrict (h : x.Good) (g : e.Good) (s : ℝˢ) (p : Site → Site) (l : Legal p)
    (onv : ∀ v, e.On (p v) ↔ x.On v)
    (props : ∀ v, x.On v →
      e.mode (p v) = x.mode v ∧ e.offset (p v) = s + x.offset v ∧
      e.dist 0 (p v) = x.dist 0 v ∧ e.prev (p v) = p (x.prev v) ∧ e.next (p v) = p (x.next v))
    (v : Site) :
    D.run e 0 f X (p v) = D.run x 0 (f.shift s) X v := by
  symm
  refine congrFun (D.run_eq _ X h damp_zero (fun v => D.run e 0 f X (p v)) (by legal)
    (fun v t => D.run_off _ _ X (mt (onv v).mp t)) ?_) v
  intro u t
  have b := (onv u).mpr t
  obtain ⟨m,k,d,a,c⟩ := props u t
  have z : e.tag 0 f (p u) = x.tag 0 (f.shift s) u := by
    simp only [Template.tag,Template.fuel,g.scale_zero b,h.scale_zero t,Template.power,
      Fuel.shift_shift,k]
    rw [m]
  conv_lhs => rw [D.run_on f X g damp_zero b,d,z]
  apply Weights.pin_irrel _ _ (h.no_feed t).1 <;> simp [Template.wire,a,c]


theorem out_shift (h : x.Good) {s} (g : (x.shift s).Good) :
    D.out (x.shift s) f X = D.out x (f.shift s) X := by
  rw [out,out,show (x.shift s).terminal = x.terminal by standardize; rfl]
  refine D.restrict _ _ h g _ (fun v => v) (by legal) ?_ ?_ _
  · standardize; exact (x.shift_restrict s).on
  standardize; exact (x.shift_restrict s).props

theorem path_ends {y : Template} {a : Gate}
    (hx : x.Good) (hy : y.Good) (g : (Template.fork a x y).Good)
    (m : a.mode ≠ .ignite) :
    D.path (.fork a x y) f X 0 = D.out x f X ∧
      D.path (.fork a x y) f X a.k = D.out y f X := by
  have eq : (Template.fork a x y).along 0 = pushIn (std false) x.terminal ∧
      (Template.fork a x y).along a.k = pushIn (std true) y.terminal := by
    standardize with hx hy g m
    obtain ⟨l,r⟩ := Spec.Term.fork_branches a x y
    obtain ⟨p,q⟩ := Spec.Term.along_ends g
    exact ⟨p.trans (l.input m hx.terminal_on),q.trans (r.input m hy.terminal_on)⟩
  rw [path,path,eq.1,eq.2,out,out]
  constructor
  · rw [D.restrict _ _ hx g 0 _ (by legal),Fuel.shift_zero]
    · standardize; exact (Spec.Term.fork_branches a x y).1.restrict.on
    standardize; exact (Spec.Term.fork_branches a x y).1.restrict.props
  · rw [D.restrict _ _ hy g 0 _ (by legal),Fuel.shift_zero]
    · standardize; exact (Spec.Term.fork_branches a x y).2.restrict.on
    standardize; exact (Spec.Term.fork_branches a x y).2.restrict.props

theorem path_center (h : e.Good) :
    D.path e f X e.root.mid = D.out e f X := by
  rw [path,out,show e.along e.root.mid = e.terminal by standardize with h; exact h.center]

end OAI.NumberTheory.RankCircuits.Harp.Instrument
