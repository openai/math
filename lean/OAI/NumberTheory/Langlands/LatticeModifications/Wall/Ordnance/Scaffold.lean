module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Schedule
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Leg
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Duet
public import OAI.NumberTheory.Langlands.LatticeModifications.Desk.Util

/-!
# Finite refinement scaffold

The basic coherence issue is solved by booking within a chamber.
Legs about to be compared about a formula agreed on earlier can be
refined to any sufficiently refined active testing rig, *compatibly*.
This suffices to resolve arbitrary finite diagrams.

Where booking is not requested (one side of a wall), the comparison
itself indicates which refinement leg to take.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Ordnance

open AG Lab Filter Plaques

variable {R : Roster} {S T : Shape R} {A : Ordnance S} {B : Ordnance T}
    {σ τ ρ : Type} [Finite σ] [Finite τ] [Finite ρ]

namespace ChartBook

/-- Environment for finite identities. Each active rig refines
eventually, with arrow price transport. -/
structure Scaffold (b : A.ChartBook σ) : Prop where
  ample : (atTop : Filter A.Rig).NeBot
  active : ∀ᶠ X : A.Rig in atTop, b.shelf.Active X
  runs {X : A.Rig} (h : b.shelf.Active X) :
    ∀ᶠ Y : A.Rig in atTop, ∀ g (a : X.Arrow Y),
      ∃ i : (b.quote X h).Leg (b.quote Y g) Eq LinearMap.id,
        i.map.Subway ∧ i.map.fee = a.transplant.fee

lemma Scaffold.reserved {b : A.ChartBook σ} (s : b.Scaffold)
    {X : A.Rig} (h : b.shelf.Active X) :
    ∀ᶠ Y : A.Rig in atTop, ∀ g,
      ∃ i : (b.quote X h).Leg (b.quote Y g) Eq LinearMap.id,
        (Chord.refl ..).Reserved (b.booking X) (b.booking Y) i.map := by
  filter_upwards [s.runs h,eventually_ge_atTop X] with Y run le
  intro g
  obtain ⟨a⟩ := le
  obtain ⟨i,w,e⟩ := run g a
  refine ⟨i,w, fun _ => .mk ?_⟩
  rintro Z _ ⟨c,rfl⟩
  exact ⟨a.trans c, by rw [e,Rig.Arrow.transplant_trans]; rfl⟩

end ChartBook

variable {l : A.Leaf σ} {f : Chord A σ B τ} {b : B.ChartBook τ}

/-- A leg for a leaf at a given active rig in the chart book.
The chord allows comparisons from one chamber to another. -/
structure Dock (l : A.Leaf σ) (f : Chord A σ B τ) (b : B.ChartBook τ)
    {X} (h : b.shelf.Active X) where
  leg : l.val.Leg (b.quote X h) f.call f.width
  reserved : f.Reserved l.book (b.booking X) leg.map

namespace Dock

variable {X : B.Rig} {h : b.shelf.Active X}

def load (i : Dock l f b h) : (b.q X).desk.Script :=
  i.leg.hom.script l.script

lemma eligible (i : Dock l f b h) : (b.q X).dir.Eligible i.load :=
  i.leg.eligible l.eligible

def lift (i : Dock l f b h) {Y g}
    (j : (b.quote X h).Leg (b.quote Y g) Eq LinearMap.id)
    (r : (Chord.refl ..).Reserved (b.booking X) (b.booking Y) j.map) :
    Dock l f b g :=
  ⟨i.leg.thenEq j,i.reserved.thenEq r⟩

lemma load_lift (i : Dock l f b h) {Y g} (j : (b.quote X h).Leg (b.quote Y g) Eq LinearMap.id) (r) :
    (i.lift j r).load = j.hom.script i.load := by
  change (i.leg.thenEq j).hom.script _ = _
  rw [i.leg.hom_thenEq, Desk.Hom.script_comp]
  rfl

section
variable {b : A.ChartBook τ} {X : A.Rig} {h : b.shelf.Active X}
    {f : Chord A σ A τ}

lemma booked (p : f.pin) (i : Dock l f b h) :
    l.book.atRig X i.leg.map.fee := by
  have r : (b.booking X).atRig X LinearMap.id :=
    ⟨.refl _, by rw [Rig.Arrow.transplant_refl]; rfl⟩
  obtain ⟨lift⟩ := i.reserved.pass p
  exact lift r

lemma pinned (p : f.pin) (u : l.book.Unique) (i j : Dock l f b h) : i = j := by
  have e : i.leg.map = j.leg.map :=
    Counter.Map.ext (i.leg.base.trans j.leg.base.symm) (u (i.booked p) (j.booked p))
  obtain ⟨⟨_,_⟩,_⟩ := i
  obtain ⟨⟨_,_⟩,_⟩ := j
  cases e
  rfl

end
end Dock

lemma Interval.hears_hom {m : Interval} {P Q : Desk} {x y}
    (h : m.hears P x y) (u : P.Hom Q) :
    m.hears Q (u.script x) (u.script y) := by
  cases m with
  | equal => exact u.agree h
  | scale => exact u.blend h
  | wall => exact u.cong h

lemma Duet.runs {k : B.Leaf ρ} {g : Chord B ρ B τ} {m : Interval}
    (d : Duet b f g m l k) (s : b.Scaffold) :
    ∀ᶠ Y : B.Rig in atTop, ∀ h : b.shelf.Active Y,
      ∃ (i : Dock l f b h) (j : Dock k g b h), m.hears _ i.load j.load := by
  obtain ⟨X,h,i,j,r,t,e⟩ := d
  filter_upwards [s.reserved h] with Y p
  intro w
  obtain ⟨z,u⟩ := p w
  refine ⟨Dock.lift ⟨i,r⟩ z u, Dock.lift ⟨j,t⟩ z u, ?_⟩
  rw [Dock.load_lift,Dock.load_lift]
  exact Interval.hears_hom e _

namespace Leaf

abbrev Home (l : A.Leaf σ) (b : A.ChartBook σ) {X : A.Rig} (h : b.shelf.Active X) :=
  Dock l (.refl ..) b h

variable {b : A.ChartBook σ} {k r : A.Leaf σ} {c : ℂ}

lemma Same.runs (e : Same b l k) (s : b.Scaffold) :
    ∀ᶠ Y : A.Rig in atTop, ∀ h : b.shelf.Active Y,
      ∃ (i : l.Home b h) (j : k.Home b h), (b.q Y).desk.Agree i.load j.load :=
  Duet.runs (m := .equal) (f := .refl ..) (g := .refl ..) (l := l) (k := k) e s

lemma Mix.runs (e : Mix b l k c r) (s : b.Scaffold) :
    ∀ᶠ Y : A.Rig in atTop, ∀ h : b.shelf.Active Y,
      ∃ (i : l.Home b h) (j : k.Home b h) (p : r.Home b h),
        (b.q Y).desk.Blend i.load j.load c p.load := by
  obtain ⟨X,h,i,j,p,r,t,o,m⟩ := e
  filter_upwards [s.reserved h] with Y up
  intro w
  obtain ⟨z,u⟩ := up w
  refine ⟨Dock.lift ⟨i,r⟩ z u,Dock.lift ⟨j,t⟩ z u,Dock.lift ⟨p,o⟩ z u,?_⟩
  rw [Dock.load_lift,Dock.load_lift,Dock.load_lift]
  exact z.hom.blend m

end Leaf

lemma Offer.Valid.docks {b : A.ChartBook σ} {w : A.Offer σ} (v : w.Valid b)
    (s : b.Scaffold) (δ) {c} (hc : A.D.plaques.Coin w.U w.O c) :
    ∀ᶠ Y : A.Rig in atTop, ∀ h : b.shelf.Active Y, Nonempty ((w.leaf δ c).Home b h) := by
  have e := v.union δ (by simp) hc (coin_empty ..) (by simpa)
  filter_upwards [e.runs s] with Y p
  intro h
  obtain ⟨_,j,_⟩ := p h
  exact ⟨j⟩

end Ordnance
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
