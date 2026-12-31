module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Chamber
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Desk

/-!
# Shifted snapshots
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

variable {R : Type} [CommRing R] {k : ℕ}

namespace Chamber
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

/-- Two snapshots of the same chamber, viewed with different shear.

This lets us dispense with representing actual marker shear actions
horizontally. To synthesize a controller shear, use the columns in
both snapshots. -/
structure Snap (C C' : Chamber R k L) (v : WX R k) : Prop where
  row (a u h) : (C'.D a u h).pos = (C.D (a + u • v) u h).pos
  static (s : Set (Pen k)) {A : Block R k} (ha : A ≤ block s) (hu : .u ∉ s)
    (hv : wav v ∈ block sᶜ) : C'.X A = C.X A

end Chamber

section
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L]

/-- A cut on either side of the score. -/
def Face (P : Biscore L) (x : L) : Prop :=
  (∃ t, x = P.pos.ge t) ∨ (∃ t, x = P.neg.ge t)

end

variable {t : Terrain} (d : Desk t)

/-- From the strong palette. -/
def Strong (x : d.F.Single) : Prop := ∃ y, d.sf y = x

def StrongKey (P : Biscore d.F.Single) : Prop :=
  ∀ ⦃x⦄, Face P x → Strong d x

def FlatKey (P : Biscore d.F.Single) : Prop :=
  ∀ ⦃x⦄, Face P x → d.Horiz x

/-- Splitting of x by P when read at pitch i. -/
def Chops (p : t.good) (i : ℤ) (P : Biscore d.F.Single) (x : d.F.Single) : Prop :=
  ∀ z : ℝ, ∃ u v, d.sf u = P.pos.ge z ∧ d.sf v = P.neg.gt (-z) ∧ d.Switch p i u v x

/-- Splitting of every cut of Q. -/
def Connects (p : t.good) (i : ℤ) (P Q : Biscore d.F.Single) : Prop :=
  ∀ ⦃x⦄, Face Q x → Chops d p i P x

namespace Chamber

/-- Palette levels and switch conditions on residue readings.

Convention: row viewed at pitch i, relative to column, reads c(p,i).
Our input sequence is even; the sign twist has no effect.
-/
structure Play (C : Chamber R k d.F.Single) (c : Nat.Primes → ℤ → R) : Prop where
  H : FlatKey d C.H
  X (A) : FlatKey d (C.X A)
  D (a u h) : StrongKey d (C.D a u h)
  switch (p : t.good) (i a h) : Connects d p i (C.D a (c p i) h) C.F

/-- A seeded station chamber with shifted snapshots. -/
structure Loaded (C : Chamber R k d.F.Single) (c : Nat.Primes → ℤ → R) (r : ℝ) : Prop where
  sound : C.Sound r 1
  seed : C.Seed r 1
  play : C.Play d c
  snap (v) : ∃ C', C.Snap C' v ∧ C'.Sound r 1 ∧ C'.Play d c

end Chamber

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
