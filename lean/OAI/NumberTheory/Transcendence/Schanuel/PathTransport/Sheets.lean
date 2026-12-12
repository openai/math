module

public import OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Permutations
public import OAI.NumberTheory.Transcendence.Schanuel.Meromorphic.MarkedPoint
public import OAI.NumberTheory.Transcendence.Curves.Taylor.SpectralKit

/-!
# Finite-sheet marker interface

On a short travel (one moving target i), use a cover of the punctured
line. For each dot label its sheets by permutations on the pair-register.
Marker transport has exact compatibility with moving the dot locally.
Consequently the Cauchy gate is genuinely near identity. Also the
permutations are Galois-related, making these gates equivariant
between the arithmetic template and the packets.

When we trivialize by labeling sheets, regard a mark as a bijection
*to* the duo at the current site, *from* the duo with that dot removed
(replaced by the unit dot).

`HasMarkedCover` asserts existence of a cover with a polynomial splitting bound.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel.PathTransport

open Curves Holonomy

variable {p : Pole} {n b : ℕ} {ι : Type}

theorem mem_base (d : Dot p) : d.z ∈ Meromorphic.Base p.line :=
  (p.line.solEquiv (algebraMap ℚ ℂ) d.pt).property

theorem base_iff (z : ℂ) : z ∈ Meromorphic.Base p.line ↔ Safe p z := by
  rw [p.safe_iff]
  rw [Meromorphic.Base, Meromorphic.poles, Holonomy.Pole.line, U_poleLine]

structure Marker (p : Pole) (n b : ℕ) where
  cover : Cover p.line
  labels {ι : Type} [Fintype ι] [DecidableEq ι] (L : Type) (i : ι) (d : Dot p) :
    cover.Fiber (algebraMap ℚ ℂ) d.z → Equiv.Perm (RegisterPair b L (Ix n ι))

def resets [DecidableEq ι] (i : ι) (s : Holonomy.Site p ι) : Holonomy.Site p ι :=
  Function.update s (i,true) 1

def Marker.mark (M : Marker p n b) [Fintype ι] [DecidableEq ι]
    (L : Type) (i : ι) (d : Dot p) :
    Meromorphic.Point M.cover (RegisterPair b L (Ix n ι)) :=
  ⟨⟨_,mem_base d⟩, M.labels L i d⟩

structure Marker.Sound (M : Marker p n b) : Prop where
  pos : 0 < M.cover.deg
  budget : ∃ g : ℕ, M.cover.SplittingBudget g ∧
    g ≤ (2^b) ^ (Nat.card (W n) ^ 2)
  move {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : Type) (i : ι) {d : Dot p} {w} (hw : d.Sees w) :
    M.mark L i (d.go w) = (M.mark L i d).move w
  twist {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : Type) (i : ι) (d : Dot p) (g) :
    M.mark L i (d.twist g) = (M.mark L i d).shift (pairPerm n b L i g)
  gal {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : Type) (i : ι) {σ : Gal(ℂ/ℚ)} {s s' : Holonomy.Site p ι}
    (h : Holonomy.Site.Rel σ s s') {x x'}
    (hx : Sol.Conj σ x.val x'.val) :
    galPair n b L σ s s' * M.labels L i (s (i,true)) x =
      M.labels L i (s' (i,true)) x' * galPair n b L σ (resets i s) (resets i s')

class HasMarkedCover : Prop where
  exists_sound (p : Pole) (n b : ℕ) : ∃ M : Marker p n b, M.Sound

open Classical in
def marker (p : Pole) (n b : ℕ) : Marker p n b :=
  if h : ∃ M : Marker p n b, M.Sound then h.choose
  else ⟨Cover.unit _, fun _ _ _ _ => 1⟩

theorem sound_marker [HasMarkedCover] (p : Pole) (n b : ℕ) : (marker p n b).Sound := by
  rw [marker, dite_eq_left (HasMarkedCover.exists_sound p n b)]
  exact (HasMarkedCover.exists_sound p n b).choose_spec

variable (n b)

/-- Cover used with the Air gate. -/
def cover (p : Pole) (n b : ℕ) := (marker p n b).cover

theorem cover_deg_pos [HasMarkedCover] (p : Pole) (n b : ℕ) : 0 < (cover p n b).deg :=
  (sound_marker p n b).pos

variable (L : Type) [Fintype ι] [DecidableEq ι]

def mark (i : ι) (d : Dot p) : Meromorphic.Point (cover p n b) (RegisterPair b L (Ix n ι)) :=
  (marker p n b).mark L i d

theorem mark_z (i : ι) (d : Dot p) : (mark n b L i d).z = d.z := rfl

theorem mark_go [HasMarkedCover] (i : ι) {d : Dot p} {w} (hw : d.Sees w) :
    mark n b L i (d.go w) = (mark n b L i d).move w :=
  (sound_marker p n b).move L i hw

theorem mark_twist [HasMarkedCover] (i : ι) (d : Dot p) (g) :
    mark n b L i (d.twist g) = (mark n b L i d).shift (pairPerm n b L i g) :=
  (sound_marker p n b).twist L i d g

end OAI.NumberTheory.Transcendence.Schanuel.PathTransport
