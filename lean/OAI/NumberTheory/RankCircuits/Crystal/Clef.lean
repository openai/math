/- Changed for OAI.NumberTheory.EllipticRank. -/
module
public import OAI.NumberTheory.RankCircuits.Crystal.Ratline
public import OAI.NumberTheory.RankCircuits.Crystal.Turnout
public import OAI.NumberTheory.RankCircuits.Crystal.Mantle

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open NSA

open Growth ScaleSeq Square Igneous HX
set_option synthInstance.maxSize 4096

variable (z : Archive)

open Arena Tunnel
variable [PlaceAPI] [Rails] [z.Ukulele]
variable {s : Slot} {l : Low s}

open Crystal Deck Port Hearth Dynamo Harp Stencil

def OnBeat (X X' : z.Z.Pt) (m : Rod z.E) : Prop :=
  ∀ {q}, z.Guarded X m q → z.Guarded X' m q ∧ z.toot X' m q = z.toot X m q

/-- Physical pull-through allowing adjustment of the source point. -/
def BackBeat (l : Low s) (X : z.Z.Pt) (Y : (z.Pool s).Pt) (m n y : Rod z.E) (r t : ℝˢ) : Prop :=
  ∃ (C : NSA.Obj.{0}) (col : ToneSpace z.E ⟶ᵢ C) (X' : z.Z.Pt) (u : (z.Pool s).Aut),
    z.Exposed l X' ∧ X'.box rail ∧ z.Mellow col X' ∧
    z.OnBeat X X' m ∧ z.OnBeat X X' n ∧
    z.Breezy col m n y r t u ∧ u (z.onto l X') = Y

open Kick in
/-- Key spatial contract for a column. -/
def Clef (l : Low s) (X : z.Z.Pt) (Y : (z.Pool s).Pt)
    (a : Duet) (b : Row) (p o : Dir) :=
  ∀ v, z.BackBeat l X Y (ribbon z.E a v (Kick.X p o)) (ribbon z.E a v (Kick.Y o))
    (oneRow z.E b v) (run p o) (walk p o)

variable {z} {X : z.Z.Pt} {Y : (z.Pool s).Pt}

variable [z.RichHarp]

lemma BackBeat.riff {m n y r t} (h : z.BackBeat l X Y m n y r t)
    (hr : Hub r) (ht : Hub t) {q} (neck : Neck z.E q)
    (g : z.Guarded X m (q/r^2)) (k : z.Guarded X n (q/t^2)) :
    z.Riff Y y q (z.toot X m (q/r^2)) := by
  obtain ⟨_,_,_,_,x,b,w,g',k',breeze,rfl⟩ := h
  rw [← (g' g).2]
  exact Exploit.riff ⟨x,b,w,hr,ht,neck,(g' g).1,(k' k).1,breeze⟩

variable {a b : Duet} (adj : Adjacent a b) {c d : Clocks} {o : RealM} {j : Legs}

include adj

open Kick in
lemma Clef.solo (clef : z.Clef l X Y a (duetRow b j) (pace z.E c d j) (hcol o j))
    (orth : IsO o) (pair : Pairing (step z.E) (pace z.E c d j) (hcol o j))
    (clock : |tick d j| ≤ clockCap)
    (h : z.Lydian X a c) {i} (hi : Sound gS i) :
    ∃ p, h.Rates i o j p ∧ z.Song Y (duetRow b j) (tick d j) i p := by
  have hr := pair.hub_run
  have ht := pair.hub_walk
  have n := neck_rate z.E (duetRow b j) clock hi.sized
  have focus (k) : aspect z.E a c i (Kick.X (pace z.E c d j) (hcol o j))
      (rate i z.E (duetRow b j) (tick d j) / run (pace z.E c d j) (hcol o j)^2) k
        =ₐ[gS.v] o k j := by
    rw [aspect_pace z.E adj hi.sized c d j hr]
    have t := pair.run_X k
    rw [hcol_apply] at t
    trop only [t]
  refine ⟨_,h.rates_toot hi orth (n.div hr) focus,
    (clef _).riff hr ht n
      (h.guarded hi ?_ (n.div hr) (fun k => by trop only [focus k, orth.entry k j]))
      (h.guarded hi ?_ (n.div ht) ?_)⟩
  · intro k
    trop only [pair.X_bounds k]
  · intro k
    trop only [Pairing.Y_bounds (hcol o j) k]
  · intro k
    rw [aspect_pace z.E adj hi.sized c d j ht]
    trop only [Pairing.walk_Y (pace z.E c d j) (hcol o j) k]

omit adj

variable [z.Printer]

/-- Last spatial contract. -/
def Dance (z : Archive) [z.Ukulele] [z.Printer] :=
  ∀ {s} (l : Low s) {a b} (h : Adjacent a b) {f c u d v}, Tour f c u d v →
    ∀ {m p x}, z.Fired p (flare a c m) x → FreshPair p b →
      ∀ j, z.Clef l x (z.haul s h f u v (z.onto l x))
        a (duetRow b j) (pace z.E c d j) (hcol (gait f c u d v) j)

theorem Dance.haulage [z.Weld] (dance : z.Dance) : z.Haulage := by
  intro s l a b h f c u d v tour m p x hot fresh k sp
  have clef := dance l h tour hot fresh
  have orth := tour.fits.isO
  have bounds := tour.room'.bound
  have lyr := Fired.lydian hot
  exact concert_two hot (tick_h _ ▸ bounds 0) (tick_v _ ▸ bounds 1)
    (fun i hi => lyr.finale hi orth fun j =>
      (clef j).solo h orth (tour.pairing _ _) (bounds j) lyr hi) sp

end OAI.NumberTheory.RankCircuits.Archive
