module
public import OAI.NumberTheory.Langlands.LatticeModifications.Linked

/-!
# Literal placement for binary contact

Use two slots over the *same* geometry, before choosing cuts or clocks.
Here geometry is ordinary: the two orderings in the quake coincide
(no exchange). Use `Stays` to specify the quake; whenever we require
it we want the tags literally as given. This is the low data for
peak comparison. Here X and Y designate the two slots in order;
when we use a scenery of a root and a satellite, the root is X.

Speeds `w` are per unit contact duration; the two slots use the
same native clocks for this test (not necessarily the same
as their geometric widths).

An archimedean link has the orientation `Y = Xg`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open FieldSetup FieldSetup.Scope

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}

structure Spire (l : S.Scope p) where
  q : l.Quake
  x : ℕ
  y : ℕ
  w : S.clock.Panel → ℝ

namespace Spire

variable {l : S.Scope p} (s : Spire l) {Y : ℕ → S.QuakeShape}

def slots : Finset ℕ := {s.x, s.y}

theorem x_mem : s.x ∈ s.slots := Finset.mem_insert_self ..

theorem y_mem : s.y ∈ s.slots := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

structure Sane : Prop where
  diff : s.x ≠ s.y
  ordinary : s.q.shape.Ordinary
  native : S.clock.Native p (s.q.shape.order false) s.w

def Rational : Prop := ∀ j, ∃ r : ℚ, (r : ℝ) = s.w j

structure Stays (v : Venue l Y) : Prop where
  x : v.quake s.x = s.q
  y : v.quake s.y = s.q

def Gateway (k : Set (Offset S.n F)) (x y : s.q.Pair) : Prop :=
  ∃ g ∈ k, y.label = (Offset.adel g)⁻¹ • x.label

variable {s} {v : Venue l Y}

def castPair {q r : l.Quake} (h : q = r) : q.Pair ≃ r.Pair :=
  Equiv.cast (congrArg Quake.Pair h)

theorem castPair_label {q r : l.Quake} (h : q = r) (x : q.Pair) :
    (castPair h x).label = x.label := by cases h; rfl

namespace Stays

variable (h : s.Stays v)

def left (P : v.Pose s.slots) : s.q.Pair :=
  castPair h.x (P.pair ⟨s.x,s.x_mem⟩)

def right (P : v.Pose s.slots) : s.q.Pair :=
  castPair h.y (P.pair ⟨s.y,s.y_mem⟩)

theorem left_label (P : v.Pose s.slots) :
    (h.left P).label = P.label ⟨s.x,s.x_mem⟩ :=
  castPair_label ..

theorem right_label (P : v.Pose s.slots) :
    (h.right P).label = P.label ⟨s.y,s.y_mem⟩ :=
  castPair_label ..


private theorem castPair_link {q r q' r' : l.Quake}
    (a : q = q') (b : r = r') (x : q.Pair) (y : r.Pair) (w t g) :
    (castPair a x).Link (castPair b y) w t g ↔ x.Link y w t g := by cases a; cases b; rfl

theorem linked_iff (P : v.Pose s.slots) (t k) :
    P.Linked s.x s.y s.w t k ↔
      s.Gateway k (h.left P) (h.right P) ∧
        s.q.Contact s.w t ((h.left P).string false) ((h.right P).string false) := by
  have e g :
      ((h.right P).label = (Offset.adel g)⁻¹ • (h.left P).label ∧
        s.q.Contact s.w t ((h.left P).string false) ((h.right P).string false)) ↔
      (P.pair ⟨s.x,s.x_mem⟩).Link (P.pair ⟨s.y,s.y_mem⟩) s.w t g :=
    Quake.Pair.link_iff.symm.trans (castPair_link ..)
  constructor
  · rintro ⟨_,_,g,hg,hg'⟩
    obtain ⟨z,c⟩ := (e g).mpr hg'
    exact ⟨⟨g,hg,z⟩,c⟩
  · rintro ⟨⟨g,hg,z⟩,c⟩
    exact ⟨s.x_mem,s.y_mem,g,hg,(e g).mp ⟨z,c⟩⟩

end Stays

variable (s)
open Classical in
/-- Use a reading on the pair of sites on actual venues, with fallback zero. -/
def read (f : s.q.Pair → s.q.Pair → ℝ) (P : v.Pose s.slots) : ℝ :=
  if h : s.Stays v then f (h.left P) (h.right P) else 0

variable {s}

theorem Stays.read (h : s.Stays v) (f) (P : v.Pose s.slots) :
    s.read f P = f (h.left P) (h.right P) :=
  dite_eq_left h

end Spire
end OAI.NumberTheory.Langlands.LatticeModifications
