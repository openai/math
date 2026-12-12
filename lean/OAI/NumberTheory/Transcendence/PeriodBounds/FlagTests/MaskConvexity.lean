module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ClosureLattice
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ApartmentTracks
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdModels

/-!
# Mask representation and convexity (*Arithmetic estimates* B.15 and commentary)

On a finite register with a clear chart we describe the mask as a tile,
with **full** payment. This works for any unit of step. In a cold model
the resulting lattice agrees with that of the adapted tile.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
open OAI.NumberTheory.Transcendence.Schanuel Presentation Tensor Tensor.Flat
open GHZ (Tile)

variable {n : ℕ}

section finite

-- Spec presentation of the form of mask tile, so the implementation
-- and proofs are not needed to state the representation theorem.
namespace SupportedAction

abbrev Port (X : Type) (n : ℕ) :=
  let Z := Fin n → X
  (Z × Z) × (Z × Z)

variable {X Y : Type} {g : AddCommGroup X} {k : AddCommGroup Y}

def placement (h M : ℝ) (p : Pos n) : Layout ℝ (Port X n) :=
  ((Layout.atom (-(M*h)) _).prod
      (Layout.pi fun i => Layout.atom (p.1 i*h) X)).prod
    ((Layout.atom (M*h) _).prod
      (Layout.pi fun i => Layout.atom (p.2 i*h) X))

open Classical in
def entries (c : Chart g k n) : Matrix Y (Port X n) ℂ :=
  Matrix.of fun y z =>
    if z.1.2 = z.1.1 + c.B y ∧ z.2.2 = z.2.1 + c.T y then 1 else 0

variable [Fintype X]

def cost (X : Type) [Fintype X] (h M : ℝ) (p : Pos n) :=
  Real.log (Fintype.card X) * h * (2*M*n + ((∑ i, p.1 i) - ∑ i, p.2 i)/2)

def Form (c : Chart g k n) (h M : ℝ) (p : Pos n) (a : Tile Y) : Prop :=
  ∃ surj, a = {
    gen := {
      portLayout := { port := Port X n, net := placement h M p }
      mat := entries c
      surj := surj
    }
    pay := -cost X h M p
  }

lemma Form.unique {c : Chart g k n} {h M : ℝ} {p : Pos n} {a b : Tile Y}
    (ha : Form c h M p a) (hb : Form c h M p b) : a = b := by
  obtain ⟨_,rfl⟩ := ha
  obtain ⟨_,rfl⟩ := hb
  rfl

def Exact (v : Profile) : Prop :=
  ∀ {n : ℕ} {X Y : Type} [Fintype X] [Fintype Y]
    {g : AddCommGroup X} {k : AddCommGroup Y}
    (c : Chart g k n), c.Clear →
    ∀ (p : Pos n) (h M : ℝ), 0 ≤ h → ‖p‖ ≤ M →
    ∃ (a : Tile Y), Form c h M p a ∧ InMat ⊥ a.gen.mat ∧
      ∀ (s : Side), a.gen.coldVolume v s 0 = cost X h M p

end SupportedAction
end finite

variable {ι : Type} {m : ValuedScale ι} {X Y : Safe m}

open ShiftedLattice OAI.Analysis CAT
open scoped unitInterval

/-- Also allow varying fractions. -/
structure Fraction (m : ValuedScale ι) extends Drop m where
  bounds (i) : seq i ∈ I

abbrev Fraction.fixed (t : I) : Fraction m := ⟨.fixed t, fun _ => t.2⟩

def Fraction.time (t : Fraction m) : I :=
  ⟨t.lim, isClosed_Icc.mem_of_tendsto t.tends (.of_forall t.bounds)⟩

namespace ColdModel

variable [Hot] (b : ColdModel m)

def onDeck (d : Deck X Y n) (p : Course m n) :=
  b.showCold (d.play p)

def image (d : Deck X Y n) (p : Course m n) :=
  b.screen.view (d.play p)

/-- Join volume with shifts. -/
def cross {n'} {X' : Safe m} (d : Deck X Y n) (d' : Deck X' Y n')
    (p : Course m n) (p' : Course m n') (r r' : ℝ) :=
  vol (shift (b.onDeck d p) r ⊔ shift (b.onDeck d' p') r')

structure Scene : Prop where
  mask {n : ℕ} {X Y : Safe m} (d : Deck X Y n) (p : Course m n)
    (M : ι → ℝ) (hp : ∀ i, ‖p.seq i‖ ≤ M i) (hM : Cap m.U M) :
    ∃ z : Track Y,
      (∀ i, SupportedAction.Form (d.c i) (m.step i) (M i) (p.seq i) (z.tile i)) ∧
      b.showCold z = b.onDeck d p
  eq {n : ℕ} {X Y : Safe m} (d : Deck X Y n) (p : Course m n) (e : d.Pick p) :
    b.showCold e.track = b.onDeck d p
  zero {n : ℕ} {X Y : Safe m} (d : Deck X Y n) (p : Course m n) :
    vol (b.onDeck d p) = 0
  convex {n n' : ℕ} {X X' Y : Safe m} (d : Deck X Y n) (d' : Deck X' Y n')
    (p q : Course m n) (p' q' : Course m n')
    (r s r' s' : ℝ) (t : I) :
    b.cross d d' (p.mix q (.fixed t)) (p'.mix q' (.fixed t))
        ((1-t)*r + t*s) ((1-t)*r' + t*s') ≤
      algebraMap ℝ _ (1-t) * b.cross d d' p p' r r' +
        algebraMap ℝ _ (t:ℝ) * b.cross d d' q q' s s'
  interpolate {n : ℕ} {X Y : Safe m} (d : Deck X Y n) (p q : Course m n)
    (hp : b.screen.InFrame (d.play p)) (hq : b.screen.InFrame (d.play q)) (t : Fraction m) :
    b.screen.InFrame (d.play (p.mix q t.toDrop)) ∧
      b.image d (p.mix q t.toDrop) = chord (b.image d p) (b.image d q) t.time

end ColdModel

def MaskConvexityLaws : Prop :=
  (∀ v : Profile, v.Tight → OAI.NumberTheory.Transcendence.PeriodRelations.Score.Conic v → SupportedAction.Exact v) ∧
  Hot ∧ ∀ [Hot] {ι : Type} {m : ValuedScale ι} (b : ColdModel m) (v : Profile),
    b.RealizesProfile v → b.Scene

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
