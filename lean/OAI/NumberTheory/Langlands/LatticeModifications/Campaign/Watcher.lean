module

public import OAI.NumberTheory.Langlands.LatticeModifications.Viewlet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Rep
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Inlet

/-!
# The view onto the limiting scene
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign
open Filter Set Wall

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {B : Type} [Fintype B] [DecidableEq B]
  {I : Type*} {U : UFrame I} {v : I → Venue l y}
  {Q : Shape (l.roster B)} {C : Scene Q l.field}


/-- A view of a possibly large venue array, in wall scenes of
a common shape. Shape kept independent to allow geometries with
their own slot order. -/
structure Watcher (v : I → Venue l y) (Q : Shape (l.roster B)) where
  view : Viewlet l y B
  scene : I → Scene Q l.field
  sees (i) : view.Sees (v i) (scene i)

namespace Watcher

variable (w : Watcher v Q) {Z : Finset ℕ} (hv : w.view.Views Z)

def direct (v : I → Venue l y) (p : Viewlet l y B) :
    Watcher v p.shape :=
  ⟨p,fun i => p.scene (v i),fun _ => .refl⟩

def strings (i) (x : (v i).Pose Z) : (w.scene i).Strings :=
  (w.sees i).strings hv.mem x

def label (i) (x : (v i).Pose Z) : (l.setting B).D := hv.label x

def back (C : Scene Q l.field) (i) (x : (v i).Pose Z) : C.Strings :=
  (w.scene i).rep C (w.strings hv i x)

def side (n : ℕ) : Bool :=
  if h : n ∈ Z then w.view.side (hv.index.symm ⟨n,h⟩) else false

@[simp] lemma side_slot (b : B) :
    w.side hv (w.view.slot b) = w.view.side b := by
  unfold side
  rw [dite_eq_left (hv.mem b)]
  change w.view.side (hv.index.symm (hv.index b)) = _
  simp

end Watcher

inductive Sounding where
  | ord
  | home
  | depth (d : ℝ)
  | deep

namespace Sounding
variable (s : Sounding) (side : ℕ → Bool)

def Tested (n : ℕ) {Z} {v : Venue l y} (x : v.Pose Z) : Prop :=
  match s with
  | ord => ∀ z, ((x.pair z).string (side z)).Anchored ((n:ℝ)+1)⁻¹ n
  | home => x.Moored n
  | depth d => x.Anchored d n
  | deep => True

def dom (r : Station I l y) (U : UFrame I) (A : Badges) :
    Set (U.Sky (r.poses A)) :=
  match s with
  | ord => r.Inlet U A side
  | home => r.Home U A
  | depth d => r.Below U A d
  | deep => r.Abroad U A

lemma mem_dom {r : Station I l y} {A} {x} :
    x ∈ s.dom side r U A ↔
    ∃ n, x ∈ U.sees {y | r.Allows A n y.1 y.2 ∧ s.Tested side n y.2} := by
  cases s
  · exact mem_iUnion
  · exact mem_iUnion
  · exact mem_iUnion
  · simp [dom, Station.Abroad, Tested]

end Sounding


namespace Sounding
lemma isOpen_dom (s : Sounding) (side : ℕ → Bool) (r : Station I l y)
    (U : UFrame I) (A : Badges) :
    IsOpen (s.dom side r U A) := by
  rw [show _ = ⋃ n, _ from Set.ext fun x => (@mem_dom ..).trans mem_iUnion.symm]
  exact isOpen_iUnion fun _ => (U.isClopen_sees _).isOpen

lemma Tested.mono {s : Sounding} {side : ℕ → Bool} {n m : ℕ}
    {Z} {v : Venue l y} {x : v.Pose Z}
    (t : s.Tested side n x) (le : n ≤ m) : s.Tested side m x := by
  cases s
  · exact fun _ => (t _).mono (by gcongr) le
  · exact Venue.Pose.Moored.mono t le
  · exact Venue.Pose.Anchored.mono t le_rfl le
  · trivial

end Sounding
end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
