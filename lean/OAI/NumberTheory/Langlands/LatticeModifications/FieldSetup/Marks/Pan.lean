module

public import OAI.NumberTheory.Langlands.LatticeModifications.Engine.Control
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Marks.Song
public import OAI.NumberTheory.Langlands.LatticeModifications.Kinematics
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Take

/-!
# A pan (one job type) in the pie kitchen

Specifies which marks to use, and cuts, dials and normal ranks. Each lane
produces a sample on count words from a song; these are used in the
scoring design. Each lane also has exposures on prices, integrated using
mass rather than length.

At a reading, the pan sees an array of input trajectories, and an
**output** plate (left plate if paired). On each cut it sees a bank on
each lane, with a receipt on the selected mark, through precision requested
(`depth`). The link from input trajectory to bank readout, in the paired
case, bills a normal cost (per cut, before turning), which may not exceed
the allotted gap (exponentially scaled on the cut). Link depth, in
temperature units, adds this gap on the input side.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Marks
set_option autoImplicit false

open Engine MeterTree

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {a : S.QuakeShape}

structure Pan (M : Marks a) where
  k : Option S.clock.Aux
  side : Bool
  pair : Bool
  dial : Lane pair → S.Dial
  Cut : Type
  [fin : Fintype Cut]
  slab : Cut → Slab
  rank : Cut → ℕ
  stamp : Cut → Lane pair → M.Stamp k

attribute [instance] Pan.fin

namespace Pan

variable {M : Marks a}
    (P : M.Pan)
    {p : Nat.Primes} {l : S.Scope p}
    {b : ℕ}

abbrev mark (w : P.Cut) (i : Engine.Lane P.pair) : M.Atom := ⟨_, P.stamp w i⟩
abbrev Rows := Lane P.pair
abbrev Inputs (p) := P.Rows → Traj p (S.Idx P.k)


def tape (s : M.Song b) (w i) := Tape.read (s (P.mark w i))

structure Good (p : Nat.Primes) : Prop where
  cover : Slab.Cover p P.slab
  sorted (i) : (P.dial i).Sorted p a P.side
  rank : P.pair = false → ∀ w, P.rank w = 0

open Digit Real

/-- Geometric reading on one cell. -/
def Sample (D : ℕ) (X : P.Inputs p) (Y : l.Plate a P.side) (w : P.Cut)
    (depth gap cost : ℝ) (s : M.Song b) (f : M.Atom → ℝ) : Prop :=
  ∃ z : P.Rows → S.Bank P.k (FrameC p),
    (∀ i, S.Receipt D depth (z i) (s (P.mark w i)) (f (P.mark w i))) ∧
    ∀ u m, (P.slab w).Hit p m u →
      let y i := Y.take (P.dial i) (u + m * logP p) m (z i)
      (P.pair = false → ∀ i, (X i).M u = y i) ∧
      (∀ h, Link ((gap+depth)*exp (-u)) (depth*exp (-u)) ((p.val:ℚ)^S.extraExp)
        ((X (Engine.left _)).M u) ((X (right h)).M u) (y (Engine.left _)) (y (right h))
        (P.rank w) ((p.val:ℝ)^m * cost))

structure Taste (D : ℕ) (X : P.Inputs p) (Y : l.Plate a P.side)
    (depth gap : ℝ) (s : M.Song b) (f : M.Atom → ℝ) (cost : P.Cut → ℝ) : Prop where
  sample (w) : P.Sample D X Y w depth gap (cost w) s f
  unary (h : P.pair = false) (w) : cost w = 0
  normal (w) : 0 ≤ cost w ∧ exp (P.slab w).stop * cost w ≤ gap


abbrev dim := Fintype.card (S.Idx P.k)

lemma tape_bound (s : M.Song b) (w i v j) : P.tape s w i v j ≤ P.dim :=
  (s (P.mark w i)).bound _

end Pan
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Marks
