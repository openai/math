/- Changed for OAI.NumberTheory.EllipticRank: sparse legality port. -/
module
public import OAI.NumberTheory.RankCircuits.Dynamo.Spare
public import OAI.NumberTheory.RankCircuits.Dynamo.Contraction
public import OAI.NumberTheory.RankCircuits.Dynamo.StartTrail
public import OAI.NumberTheory.RankCircuits.Dynamo.Mutual

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Instrument
open NSA hiding Solo
open Growth Tally Dynamo Arena Igneous ScaleSeq Hearth Harp
set_option synthInstance.maxSize 4096

local notation "𝕜" => topS.R
local notation "ρ" => topS.res

variable {A : Arena topS} [A.BoxCompact] {E : EC.Env} {V : A.Obj} (D : Instrument E V)

open Crystal.Deck

structure Engine (S : V.Pt) : Prop extends D.Physics S where
  recycle : D.Recyclable S

namespace Recycles

variable {D} {S X : V.Pt} {g : Row ⟶ᵢ Row} {i : V.Aut}
variable (k : D.Recycles S g i)
variable (x : i X = X)

theorem tag (e : Template) (r f v) :
    e.tag r (f.rename g) v = (e.tag r f v).rename g := by
  unfold Template.tag Template.fuel
  split <;> simp [Fuel.shift_rename]

include k x
variable {u : ℝˢ} (d : Damp u)
include d

theorem run (f : Fuel) :
    D.run Zoom.final u (f.rename g) X = fun v => i (D.run Zoom.final u f X v) := by
  refine run_eq _ _ _ Zoom.final_good d _ (by legal) ?_ ?_
  · intro v t; rw [D.run_off u f X t,x]
  intro v t; rw [D.run_on _ _ Zoom.final_good d t,k.prox_cost,tag]

theorem value (f : Fuel) :
    D.value Zoom.final u (f.rename g) X = D.value Zoom.final u f X := by
  have b r : stageBase E (g r) = stageBase E r :=
    stageBase_congr E (k.keeps.level _) (k.keeps.bit _)
  have p : (f.rename g).base E = f.base E := by
    cases f using Fuel.cases <;> simp [Fuel.base,b]

  unfold Instrument.value
  apply congrArg
  funext v
  simp [price,toll,spanCost,Template.refund,rebate,p,k.run x d,tag,k.cost]

end Recycles

variable (S : V.Pt)

/-- Selection potential from activation energy. -/
def bid (u : ℝˢ) (h : Hist) (f : Fuel) :=
  D.value Zoom.final u f (D.start S h)

/-- Selected activation state at feedback u. -/
def endpt (u : ℝˢ) (h : Hist) (f : Fuel) :=
  D.run Zoom.final u f (D.start S h) Zoom.final.terminal

def primary (h : Hist) (r : Row) (a : Solo) := D.single r a (D.start S h)
def chord (h : Hist) (r : Row) (a : Duo) := D.duoseg r a (D.start S h)

@[legal] theorem legal_bid : Legal (D.bid S) := by unfold bid; legal
@[legal] theorem legal_endpt : Legal (D.endpt S) := by unfold endpt; legal
@[legal] theorem legal_primary : Legal (D.primary S) := by unfold primary; legal
@[legal] theorem legal_chord : Legal (D.chord S) := by unfold chord; legal

/-- Operation on any input by a command stepping from h. -/
def stepMap (h : Hist) := D.advance (wick h.retire)

namespace Engine

variable {D S} (p : D.Engine S) {h : Hist} (o : h.OK)
include p o

theorem row {r s} (l : kind r = kind s) (x : h.Fresh r) (y : h.Fresh s) :
    (∀ {u}, Damp u → ∀ t, D.bid S u h (.one s t) = D.bid S u h (.one r t)) ∧

    (∀ a b, (D.primary S h s a).d (D.primary S h s b) =
      (D.primary S h r a).d (D.primary S h r b)) ∧
    (∀ a b, (D.chord S h s a).d (D.chord S h s b) =
      (D.chord S h r a).d (D.chord S h r b)) := by
  obtain ⟨g,m,e,t⟩ := permute_row l x y
  obtain ⟨i,k⟩ := p.recycle g m
  have fx := k.fixes (D.trail_start S o) e
  have n z : Fuel.one s z = (Fuel.one r z).rename g := by simp [t]
  have first a : D.single s a (D.start S h) = i (D.single r a (D.start S h)) := by
    rw [single,single,n,k.run fx damp_zero]
  refine ⟨fun d z => by rw [bid,bid,n,k.value fx d],?_,?_⟩
  · simp [primary,first]
  simp [chord,duoseg,first,← i.map_seg]

theorem duet {d e : Duet} (l : ifst d = ifst e) (x : h.Free d) (y : h.Free e)
    {u} (b : Damp u) :
    (∀ c, D.bid S u h (both e c) = D.bid S u h (both d c)) ∧
    (∀ c t, (D.endpt S u h (both e c)).d (D.endpt S u h (both e t)) =
      (D.endpt S u h (both d c)).d (D.endpt S u h (both d t))) := by
  obtain ⟨g,m,n,t⟩ := permute_duet l x y
  obtain ⟨i,k⟩ := p.recycle g m
  have fx := k.fixes (D.trail_start S o) n
  simp [bid,endpt,← t,k.value fx b,k.run fx b]


variable {s : 𝕜} {u : ℝˢ} {f : Fuel}

theorem session (x : h.permit.Fresh f) (b : Centered f) (d : Damp u) :
    D.Session S Zoom.final u f (D.start S h) :=
  ⟨⟨p.toPhysics,⟨_,D.trail_start S o,x⟩,b.warm⟩,Zoom.final_good,d⟩

theorem unary {r t} (x : h.Fresh r) (b : |t| ≤ horizon) (d : Damp u) :
    D.Session S Zoom.final u (.one r t) (D.start S h) :=
  p.session o (by simpa) (by simpa) d

theorem pair {d c} (x : h.Free d) (b : Center c) (v : Damp u) :
    D.Session S Zoom.final u (both d c) (D.start S h) :=
  p.session o (by simpa) (by simpa) v

omit o in
theorem step_trade {c} (j : (h.snoc c).OK) (x : (h.snoc c).permit.Fresh f) (b : Centered f)
    (rv : Zoom.final.Reversible u s) :
    D.NetTrade s Zoom.final u f f (D.start S h) (D.start S (h.snoc c))
      (fun v w =>
        (D.stepMap h c (D.run Zoom.final u f (D.start S h) v)).d
          (D.run Zoom.final u f (D.start S (h.snoc c)) w)) := by
  refine (p.session j x b rv.damp).map_trade rv rfl (D.stepMap h c)
    (by unfold stepMap; legal) (D.start_snoc S j).symm (fun _ _ => D.advance_d ..) ?_
  intro v _
  unfold stepMap toll

  trop [p.toPhysics.advance_cost (Zoom.final.tag u f v) (wick h.retire) c
    (D.run Zoom.final u f (D.start S h) v)]

end Engine

theorem step_d h c X Y : (D.stepMap h c X).d (D.stepMap h c Y) ≤ X.d Y :=
  D.advance_d ..

end OAI.NumberTheory.RankCircuits.Harp.Instrument
