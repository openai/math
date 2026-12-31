module

public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Lens

/-!
# Poses and the full system of models
-/

@[expose] public section

noncomputable section

/-!
## Poses for the standard curve

Definition fc:standard:background in Paper 2.
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open Filter

abbrev Retained := Set Nat.Primes

abbrev Pitch (p : Nat.Primes) := AddCircle (Real.log (p : ℕ))

abbrev Times := ℕ → ℝ

/-- Finite-place probes: lens bases with positive scales; also residue
bases at zero scale. In the residue case all sequences are read at 0. -/
@[ext]
structure Probe (E : Nat.Primes → Type) where
  p : Nat.Primes
  u : Ultrafilter ℕ
  point : ℕ → E p
  s : ℕ → ℝ
  ok : (∀ n, 0 < s n) ∨ (s = 0 ∧ u = pure 0 ∧ ∀ n, point n = point 0)

variable {E : Nat.Primes → Type}

namespace Probe
variable (l : Probe E)

theorem nonneg (n) : 0 ≤ l.s n := by
  rcases l.ok with h|h
  · exact (h n).le
  · rw [h.1]; exact le_rfl

def Slow (x : Times) := ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ n in l.u,
  Real.exp (x n) ≤ c * l.s n

def Fast (x : Times) := (l.s = 0 → ∀ n, x n = x 0) ∧ ∀ c : ℝ, 0 < c → ∀ᶠ n in l.u,
  l.s n ≤ c * Real.exp (x n)

def pitch (x : Times) : ℕ → Pitch l.p := fun n => x n

@[ext]
structure Class where
  ph : ℕ → Pitch l.p
  rep : ∃ x, l.Fast x ∧ l.pitch x = ph

variable {l} {x : Times}

theorem Slow.shift (h : l.Slow x) (t : ℝ) : l.Slow (fun n => x n + t) := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨Real.exp t * c, by positivity, h.mono ?_⟩
  intro n g
  rw [Real.exp_add, mul_assoc, mul_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left g (Real.exp_pos t).le

theorem Fast.shift (h : l.Fast x) (t : ℝ) : l.Fast (fun n => x n + t) := by
  refine ⟨fun e n => congrArg (· + t) (h.1 e n), fun c hc => ?_⟩
  refine (h.2 (c * Real.exp t) (by positivity)).mono fun n g => ?_
  rwa [Real.exp_add, mul_comm (Real.exp (x n)), ← mul_assoc]

def Class.shift (c : l.Class) (t : ℝ) : l.Class where
  ph n := c.ph n + t
  rep := by
    obtain ⟨x,h,e⟩ := c.rep
    refine ⟨_,h.shift t,funext fun n => ?_⟩
    rw [← e]
    rfl

end Probe

inductive Axis (E : Nat.Primes → Type)
  | gen
  | low (l : Probe E)
  | high (l : Probe E)

namespace Axis

abbrev Setting : Axis E → Type
  | gen => ℝ
  | low l => {x : Times // l.Slow x}
  | high l => l.Class

def Keeps (S : Retained) : Axis E → Prop
  | high l => l.p ∈ S
  | _ => True

theorem Keeps.mono {S T} {a : Axis E} (k : Keeps S a) (h : S ⊆ T) : Keeps T a := by
  cases a
  · trivial
  · trivial
  · exact h k

theorem keeps_univ (a : Axis E) : Keeps Set.univ a := by cases a <;> trivial

def shift (t : ℝ) : (a : Axis E) → Setting a → Setting a
  | gen, x => (x : ℝ) + t
  | low _, x => ⟨_, x.2.shift t⟩
  | high _, c => Probe.Class.shift c t

theorem shift_zero (a : Axis E) (x) : shift 0 a x = x := by
  cases a
  · exact add_zero (x : ℝ)
  · exact Subtype.ext (funext fun _ => add_zero _)
  · exact Probe.Class.ext (funext fun _ => add_zero _)

theorem shift_add (t u) (a : Axis E) (x) :
    shift (t+u) a x = shift u a (shift t a x) := by
  cases a
  · exact (add_assoc (x : ℝ) t u).symm
  · exact Subtype.ext (funext fun _ => (add_assoc _ t u).symm)
  · rename_i l
    apply Probe.Class.ext
    funext n
    exact (add_assoc ((show l.Class from x).ph n) t u).symm

end Axis

/-- All poses, before restricting the retained set. -/
structure Pose (E : Nat.Primes → Type) where
  axis : Axis E
  setting : axis.Setting

abbrev Kept (E : Nat.Primes → Type) (S : Retained) :=
  {a : Pose E // a.axis.Keeps S}

def Pose.shift (a : Pose E) (t : ℝ) : Pose E := ⟨_,Axis.shift t _ a.setting⟩

namespace Kept
variable {S T : Retained}

def gen (t : ℝ) : Kept E S := ⟨⟨.gen,t⟩,trivial⟩

def low (l : Probe E) (x : Times) (h : l.Slow x) : Kept E S :=
  ⟨⟨.low l, ⟨x,h⟩⟩, trivial⟩

def high (l : Probe E) (h : l.p ∈ S) (c : l.Class) : Kept E S :=
  ⟨⟨.high l,c⟩,h⟩

def shift (t : ℝ) (a : Kept E S) : Kept E S := ⟨a.val.shift t,a.property⟩

def incl (h : S ⊆ T) (a : Kept E S) : Kept E T := ⟨a.val,a.property.mono h⟩

end Kept

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard

/-!
## Reading operators in poses
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open Shadow Filter

variable {k W : Type} [Field k] {P : Pool W} {d : Model k P}

/-- Apertures at all finite places of the model. -/
structure Scope (E : Nat.Primes → Type) (d : Model k P) where
  rank : d.R → ℝ
  window : {p : Nat.Primes} → E p → Aperture d
  law {p} (e : E p) : (window e).Laws rank

namespace Lens

def Reads (l : Lens d) (f : ℕ → d.R) (x : l.model.R) : Prop :=
  ∃ h, l.send ⟨f,h⟩ = x

namespace Reads

variable {l : Lens d} {f g} {x y : l.model.R}

theorem unique (h : l.Reads f x) (j : l.Reads f y) : x = y :=
  h.choose_spec.symm.trans j.choose_spec

theorem scalar (c) : l.Reads (fun _ => algebraMap k _ c) (algebraMap k _ c) :=
  ⟨l.seq.algebraMap_mem c,l.send.commutes c⟩

theorem add (h : l.Reads f x) (j : l.Reads g y) :
    l.Reads (fun t => f t + g t) (x+y) := by
  obtain ⟨hx,rfl⟩ := h; obtain ⟨hy,rfl⟩ := j
  exact ⟨l.seq.add_mem hx hy,map_add l.send ⟨_,hx⟩ ⟨_,hy⟩⟩

theorem mul (h : l.Reads f x) (j : l.Reads g y) :
    l.Reads (fun t => f t * g t) (x*y) := by
  obtain ⟨hx,rfl⟩ := h; obtain ⟨hy,rfl⟩ := j
  exact ⟨l.seq.mul_mem hx hy,map_mul l.send ⟨_,hx⟩ ⟨_,hy⟩⟩

theorem move (h : l.Reads f x) (p) :
    l.Reads (fun n => d.move p (f n)) (l.model.move p x) := by
  obtain ⟨hx,rfl⟩ := h
  exact ⟨(l.moveSeq p ⟨_,hx⟩).property,(l.move_send p ⟨_,hx⟩).symm⟩

theorem supp (h : l.Reads f x) {s} (hs : On f s) : x ∈ l.model.onWord s := by
  obtain ⟨_,rfl⟩ := h
  exact l.send_onWord hs

theorem null (h : l.Reads f x) (j : l.Null f) : x = 0 := by
  obtain ⟨_,rfl⟩ := h; exact (l.send_zero _).mpr j

end Reads
end Lens

namespace Scope
variable {E : Nat.Primes → Type} (D : Scope E d)

def lens (l : Probe E) : Lens d where
  e n := D.window (l.point n)
  s := l.s
  u := l.u
  nonneg := l.nonneg
  rank := D.rank
  law _ := D.law _

abbrev axis : Axis E → Model k P
  | .gen => d
  | .low l | .high l => (D.lens l).model

abbrev model (a : Pose E) := D.axis a.axis
abbrev models (S : Retained) (a : Kept E S) := D.model a.val

end Scope

namespace Pose

variable {E : Nat.Primes → Type}

/-- A choice of representative for this pose. -/
abbrev Rep : Pose E → Type
  | ⟨.high l,c⟩ => {t // l.Fast t ∧ l.pitch t = c.ph}
  | ⟨.low ..,_⟩ | ⟨.gen,_⟩ => Unit

instance : (a : Pose E) → Nonempty a.Rep
  | ⟨.high _,c⟩ => ⟨⟨_,c.rep.choose_spec⟩⟩
  | ⟨.low ..,_⟩ | ⟨.gen,_⟩ => ⟨()⟩

def Rep.shift (u : ℝ) : {a : Pose E} → a.Rep → (a.shift u).Rep
  | ⟨.high l,_⟩, x => ⟨_,x.property.left.shift u,funext fun n =>
      congrArg (· + (u : Pitch l.p)) (congrFun x.property.right n)⟩
  | ⟨.low ..,_⟩,_ | ⟨.gen,_⟩,_ => ()

end Pose

namespace Scope
variable {E : Nat.Primes → Type} (D : Scope E d)

/-- Agreement with reading at one pose and representative. -/
def Reads (f : ℝ → d.R) : (a : Pose E) → a.Rep → (D.model a).R → Prop
  | ⟨.gen,t⟩, _, x => x = f t
  | ⟨.low l,t⟩, _, x => (D.lens l).Reads (f ∘ t.val) x
  | ⟨.high l,_⟩, r, x => (D.lens l).Reads (f ∘ r.val) x

namespace Reads

variable {D} {f g : ℝ → d.R} {a : Pose E} {x y : (D.model a).R} {r : a.Rep}

theorem unique (h : D.Reads f a r x) (j : D.Reads f a r y) : x = y := by
  obtain ⟨(_|l|l),p⟩ := a
  · exact Eq.trans h (Eq.symm j)
  all_goals exact Lens.Reads.unique h j

theorem scalar (c) : D.Reads (fun _ => algebraMap k _ c) a r (algebraMap k _ c) := by
  obtain ⟨(_|l|l),p⟩ := a
  · rfl
  all_goals exact Lens.Reads.scalar _

theorem add (h : D.Reads f a r x) (j : D.Reads g a r y) :
    D.Reads (fun t => f t + g t) a r (x+y) := by
  obtain ⟨(_|l|l),p⟩ := a
  · exact congrArg₂ (·+·) h j
  all_goals exact Lens.Reads.add h j

theorem mul (h : D.Reads f a r x) (j : D.Reads g a r y) :
    D.Reads (fun t => f t * g t) a r (x*y) := by
  obtain ⟨(_|l|l),p⟩ := a
  · exact congrArg₂ (·*·) h j
  all_goals exact Lens.Reads.mul h j

theorem move (h : D.Reads f a r x) (p) :
    D.Reads (fun t => d.move p (f t)) a r ((D.model a).move p x) := by
  obtain ⟨(_|l|l),c⟩ := a
  · exact congrArg (d.move p) h
  all_goals exact Lens.Reads.move h p

theorem supp (h : D.Reads f a r x) {s} (hs : ∀ t, f t ∈ d.onWord s) :
    x ∈ (D.model a).onWord s := by
  obtain ⟨(_|l|l),c⟩ := a
  · change x = f c at h; rw [h]; exact hs _
  all_goals exact Lens.Reads.supp h (fun _ => hs _)

theorem shift {u} (h : D.Reads f (a.shift u) (r.shift u) x) :
    D.Reads (fun t => f (t + u)) a r x := by
  obtain ⟨(_|l|l),c⟩ := a <;> exact h

end Reads
end Scope

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
