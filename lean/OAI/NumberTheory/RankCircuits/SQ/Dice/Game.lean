module

public import OAI.NumberTheory.RankCircuits.SQ.Dice.Dial

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees HX.Sizes DeckSums

variable {z : Station} {k : Setup z} {I : Deck}

/-- Game data (before specifying a stage). Cards can be grouped in
pairs to accommodate overlapping bands; at most one active in each group. -/
structure Game (k : Setup z) (I : Deck) where
  b : Bank k I
  group : I → I
  side : I → Bool
  pair {i j} : group i = group j → side i = side j → i = j
  apart {i j} : group i ≠ group j → (b.s i).Apart (b.s j)
  off : I → Trial k
  p : I → z.G.R
  ok (i : I) : Trial.Light k (2 * p i)

namespace Game

variable (a : Game k I)

@[legal] theorem legal_group : Legal a.group := legal_all _
@[legal] theorem legal_p : Legal a.p := legal_all _

theorem prob (i) : 0 < a.p i ∧ a.p i ≤ 1/3 ∧ k.W.Mod (a.p i).val⁻¹ := by
  xrtrop only [(a.ok i).pos,(a.ok i).bound,(a.ok i).small]

/-- Offset domain. -/
abbrev O (i) := (a.off i).D

@[legal] theorem legal_O : Legal a.O := legal_all _

/-- Offset expectation. -/
abbrev mean (i) := (a.off i).avg

@[legal] theorem legal_mean : Legal a.mean := Deck.legal_pi fun _ => Trial.legal_avg _

open Trial

def panel : I ⊕ I ⊕ I → Trial k :=
  Sum.elim (fun _ => (Light.half k).coin) (Sum.elim (fun i => (a.ok i).coin) a.off)

def draw := (make a.panel).choose

/-- Draw domain. -/
abbrev D := a.draw.D

/-- Overall expectation. -/
abbrev avg := a.draw.avg

@[legal] theorem legal_avg : Legal a.avg := Trial.legal_avg _

def dial (j) : a.draw.Dial (a.panel j) := (make a.panel).choose_spec.choose j

theorem free (i j) : i ≠ j → (a.dial i).Free (a.dial j) :=
  (make a.panel).choose_spec.choose_spec i j

def flip (i : I) : a.draw.Dial (Light.half k).coin := a.dial (.inl i)

def push (i) : a.draw.Dial (a.ok i).coin := a.dial (.inr (.inl i))

def knob (i) : a.draw.Dial (a.off i) := a.dial (.inr (.inr i))

def active (i : I) (d : a.D) : Prop :=
  (a.flip (a.group i)).read d = std (a.side i) ∧ (a.push i).read d = std true

/-- Offset chosen on a card. -/
def pick (i) (d : a.D) : a.O i := (a.knob i).read d

/-- Force activation with prescribed offset. -/
def force (i) (o : a.O i) (d : a.D) : a.D :=
  (a.flip (a.group i)).turn (std (a.side i)) ((a.push i).turn (std true) ((a.knob i).turn o d))

@[legal] theorem legal_active : Legal a.active := Deck.legal_pi fun i => by unfold active; legal
@[legal] theorem legal_pick : Legal a.pick := Deck.legal_pi fun _ => Dial.legal_read _
@[legal] theorem legal_force : Legal a.force := Deck.legal_pi fun i => by unfold force; legal

theorem unique {i j d} (h : a.active i d) (h' : a.active j d) (e : a.group i = a.group j) :
    i = j := a.pair e (std_injective (by rw [← h.1,← h'.1,e]))

theorem pf (i j) : (a.push i).Free (a.flip j) :=
  a.free (.inr (.inl i)) (.inl j) (by simp)

@[simp] theorem active_force (i o d) : a.active i (a.force i o d) := by
  rw [active,force,Dial.set,a.pf _ _ _ _,Dial.set]
  exact ⟨rfl,rfl⟩

@[simp] theorem pick_force (i o d) : a.pick i (a.force i o d) = o := by
  have f : (a.knob i).Free (a.flip (a.group i)) :=
    a.free (.inr (.inr i)) (.inl _) (by simp)
  have p : (a.knob i).Free (a.push i) :=
    a.free (.inr (.inr i)) (.inr (.inl i)) (by simp)
  rw [pick,force,f _ _,p _ _,Dial.set]

theorem read_force (i o d) (j)
    (f : j ≠ .inl (a.group i)) (p : j ≠ .inr (.inl i)) (m : j ≠ .inr (.inr i)) :
    (a.dial j).read (a.force i o d) = (a.dial j).read d := by
  have hf : (a.dial j).Free (a.flip (a.group i)) := a.free _ _ f
  have hp : (a.dial j).Free (a.push i) := a.free _ _ p
  have hm : (a.dial j).Free (a.knob i) := a.free _ _ m
  rw [force,hf _ _,hp _ _,hm _ _]

theorem pick_other {i j} (h : j ≠ i) (o d) :
    a.pick j (a.force i o d) = a.pick j d :=
  a.read_force i o d (.inr (.inr j)) (by simp) (by simp) (by simp [h])

theorem active_other {i j} (h : a.group j ≠ a.group i) (o d) :
    a.active j (a.force i o d) = a.active j d := by
  have hj : j ≠ i := fun e => h (congrArg _ e)
  have e : (a.flip (a.group j)).read (a.force i o d) = (a.flip (a.group j)).read d :=
    a.read_force i o d (.inl (a.group j)) (by simp [h]) (by simp) (by simp)
  have e' : (a.push j).read (a.force i o d) = (a.push j).read d :=
    a.read_force i o d (.inr (.inl j)) (by simp) (by simp [hj]) (by simp)
  rw [active,e,e']; rfl

theorem active_of_force {i j} (h : j ≠ i) {o d} (p : a.active j (a.force i o d)) :
    a.active j d :=
  (a.active_other (fun e => h (a.unique p (a.active_force ..) e)) o d).mp p

/-- Probability law on activation. -/
theorem law (i : I) (f : a.D → z.G.R) (hf : Legal f := by legal) :
    a.avg (fun d => if a.active i d then f d else 0) =
      a.p i * a.mean i (fun o => a.avg fun d => f (a.force i o d)) := by
  let t := a.flip (a.group i)
  let u := a.push i
  let b := a.side i
  let g d := if u.read d = std true then f d else 0
  let r d := f (t.turn (std b) d)
  have tf : u.Free t := a.pf _ _
  calc
    _ = a.draw.avg (fun d => if t.read d = std b then g d else 0) := by
      focus_sum
      intro d
      by_cases h : (a.flip (a.group i)).read d = std (a.side i) <;>
        simp [active, t, u, b, g, h]
    _ = _ := by
      rw [t.condition b g, show (if b then (1:z.G.R)/2 else 1-1/2) = 1/2 by split <;> cash only]
      simp only [g, tf _ _]
      rw [u.condition true r, ite_eq_left rfl, ← mul_assoc,
          show 1/2*(2*a.p i) = a.p i by cash only, (a.knob i).law _]
      rfl

theorem born (i : I) (f : a.D → z.G.R) (off : ∀ d, ¬ a.active i d → f d = 0)
    (hf : Legal f := by legal) :
    a.avg f = a.p i * a.avg (fun d => a.mean i fun o => f (a.force i o d)) := by
  refine Eq.trans ?_ ((a.law i f).trans
    (congrArg _ ((a.off i).swap a.draw _)))
  focus_sum
  intro d
  split
  · rfl
  · exact off d ‹_›

def set (d : a.D) : Finset I := Finset.univ.filter fun i => a.active i d

@[simp] theorem mem_set (d i) : i ∈ a.set d ↔ a.active i d := by simp [set]

end Game

end OAI.NumberTheory.RankCircuits.SQ.Setup
