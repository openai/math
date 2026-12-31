module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Local
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Volley

/-!
# Common-lens nesting

Through concentricity, all lenses reduce to a single screen.
The first lens even sits exactly in this screen (beam onto not needed).
Pane tags attest the entire sequence of displacements simultaneously.

`Geo.Nesting` is the law we need about the underlying common lenses.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

namespace Volley

abbrev lens (v : Volley) (g : Geo) (j : ℕ) :=
  (g.F.lens (v.shot j) (v.start g.K) (v.remote g.K j)).screen

abbrev left (v : Volley) (g : Geo) (j : ℕ) :=
  g.F.left (v.shot j) (v.start g.K) (v.remote g.K j)

abbrev right (v : Volley) (g : Geo) (j : ℕ) :=
  g.F.right (v.shot j) (v.start g.K) (v.remote g.K j)

end Volley

/-- Integer displacement. -/
def step (K : Sky) (p : Nat.Primes) (k : K.G) (z : K.Z) (j : ℤ) : K.Z :=
  z * K.disp p 1 k ^ j

/-- Single screen to observe all remote prices on simultaneously. -/
structure Forum (g : Geo) where
  p : Nat.Primes
  target : ℕ → Box
  Pane : Type
  [finite : Fintype Pane]
  addr : ℕ → Pane → g.Addr
  scene : Scene g.S Pane
  beam : Beam g.F.board scene.toScreen

attribute [instance] Forum.finite


def signed (d : Side) (j : ℕ) : ℤ := if d = .low then -j else j

namespace Forum

variable {g : Geo} (f : Forum g)

/-- Attests a tag sequence starting at `b`, through displacements
with the prescribed sign and common conjugation. -/
def Aligned (b : Box) (d : Side) (n : ℕ) : Prop :=
  ∀ i, ∃ (z : g.K.Z) (k : g.K.G),
    z.1.toAdd ∈ b.band.region ∧ g.C.tag z = f.addr 0 i ∧
      ∀ j : ℕ, 0 < j → j ≤ n →
        let z' := step g.K f.p k z (signed d j)
        z'.1.toAdd ∈ (f.target j).band.region ∧ g.C.tag z' = f.addr j i

end Forum

/-- All lenses reduce to the first, in a common screen through compatible beams. -/
def Volley.Nests (v : Volley) (g : Geo) : Prop :=
  ∃ (f : Forum g),
    f.p = v.p ∧ f.target = v.target ∧ f.Aligned v.center v.reach v.n ∧
    f.scene.Sound ∧ f.scene.rank = 1 ∧
    ∃ w : Beam (v.lens g 1) f.scene.toScreen,
      w.Exact ∧
      (∀ {A} (x : (v.lens g 1).Cut A), rk (w.cut x) = rk x) ∧
      let u := w.comp (v.left g 1)
      f.beam = u.comp (g.F.reduce (v.start g.K)) ∧
      (g.scene _).Local f.scene (f.addr 0) u ∧
      ∀ j, 2 ≤ j → j ≤ v.n →
        ∃ w' : Beam (v.lens g j) f.scene.toScreen,
          w'.comp (v.left g j) = u ∧
          (∀ A, RankBound (@w'.cut A) (v.area j / v.area 1)) ∧
          (g.scene _).Local f.scene (f.addr j) (w'.comp (v.right g j))

/-- Common lens law consumed by auxiliary recurrence. -/
def Geo.Nesting (g : Geo) : Prop :=
  ∀ v : Volley, g.K.good v.p → v.Concentric → v.Nests g

end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
