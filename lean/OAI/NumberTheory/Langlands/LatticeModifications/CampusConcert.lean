module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vox
public import OAI.NumberTheory.Langlands.LatticeModifications.Tier
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Site
public import OAI.NumberTheory.Langlands.LatticeModifications.AgendaDefs

public import OAI.NumberTheory.Langlands.LatticeModifications.CampusCapsule

/-!
# The physical experiment on a pose
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {v : Venue l y} {Z Z' : Finset ℕ}

namespace FieldSetup.Scope.Quake.Site

variable {q : l.Quake} {s : Bool}

/-- Songs at a site. -/
def songs (X : q.Site s) (t : S.clock.Color) (m : Micro) (j : m.Leaf) :
    S.chassis.Songs p m j := fun r =>
  (X.traj (S.dial t (S.chassis.variant m j r))
    (S.chassis.summand m j r)).shift (S.chassis.shift m j r)

end FieldSetup.Scope.Quake.Site

namespace Venue.Pose

def site (P : v.Pose Z) (s : Schedule S.clock) (b : Badge) (hb : b.slot ∈ Z) :
    (v.quake b.slot).Site (s.side b.col) :=
  ((P.pair ⟨_,hb⟩).site (s.side b.col)).offset (P.offset b)

def songs (P : v.Pose Z) (s : Schedule S.clock) (b : Badge) (hb : b.slot ∈ Z)
    (m : Micro) (j : m.Leaf) : S.chassis.Songs p m j :=
  (P.site s b hb).songs (s.color b.col) m j

end Venue.Pose

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]

namespace Vox
variable (D : Vox R p C)
variable (x : Badge → Chip) (m : Sigil → Micro) (r : Reserve)
  (s : Schedule S.clock) (P : v.Pose Z)

/-- One sigil; fallback bottom if the slot isn't present. -/
def signalCut (i : Sigil) : D.cuts (S.chassis.brocade R x m r i) :=
  if hi : i.1.slot ∈ Z then
    D.chip (x i.1) (r.bits i.1) (P.songs s i.1 hi (m i)) (s.score i.1)
  else ⊥

lemma signalCut_eq (i : Sigil) (hi : i.1.slot ∈ Z) :
    D.signalCut x m r s P i =
      D.chip (x i.1) (r.bits i.1) (P.songs s i.1 hi (m i)) (s.score i.1) :=
  dite_eq_left hi

/-- The generic rectangle on an arbitrary stock and pose. -/
def panelCut (a : Sigils) : D.cuts (S.chassis.cloth R x m r a) :=
  D.weave.tuck (D.signalCut x m r s P) a

lemma panelCut_merge {a b c : Sigils} (h : CatWords a b c) :
    D.weave.act (stack.merge _ h)
      (D.weave.mul (D.panelCut x m r s P a) (D.panelCut x m r s P b)) =
    D.panelCut x m r s P c :=
  D.weave.tuck_merge (D.signalCut x m r s P) h

lemma panelCut_restrict (h : Z' ⊆ Z) {a : Sigils}
    (ha : ∀ i ∈ a, i.1.slot ∈ Z') :
    D.panelCut x m r s (P.restrict h) a = D.panelCut x m r s P a := by
  refine D.weave.tuck_congr _ _ _ fun i hi => ?_
  rw [D.signalCut_eq _ _ _ _ _ i (ha i hi), D.signalCut_eq _ _ _ _ _ i (h (ha i hi))]
  rfl

end Vox

variable {I : Type*}

namespace Station
variable (r : Station I l y)

abbrev word (A : Badges) (i : I) := A.withZoom (r.lens i).zoom

abbrev lab (R : RateAtlas K) (P : Reserve) (A : Badges) (i : I) :=
  S.chassis.cloth R r.x (r.lens i).layer P (r.word A i)

abbrev bundle (D : Vox R p C) (P : Reserve) (A : Badges) (i : I) :=
  D.wire (r.lab R P A i)

/-- The generic station sample. -/
def cut (D : Vox R p C) (P : Reserve) (A : Badges) (i : I) (X : r.poses A i) :
    Sb (gen C (r.bundle D P A i)) :=
  D.panelCut r.x (r.lens i).layer P (r.s i) X (r.word A i)


/-- The station sequence capsule (unit and mass at the chosen reservation).
Mass includes the scanner score multiplier; unit does not. -/
def capsule {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    (D : ∀ i, Vox R p (C i)) (q : Gears) (P : Reserve) (A : Badges) :
    Capsule C (r.poses A) where
  bundle i := r.bundle (D i) P A i
  cut i := r.cut (D i) P A i
  mass i := P.mass A (r.micro i) * (r.s i).weight A
  unit i := P.unit A q (r.s i) r.x (r.micro i)
  mass_pos i := by positivity
  unit_pos i := by positivity

end Station

end OAI.NumberTheory.Langlands.LatticeModifications
