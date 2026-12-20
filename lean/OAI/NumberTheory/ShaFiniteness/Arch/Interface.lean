module

public import OAI.NumberTheory.ShaFiniteness.Arch.Params
public import OAI.NumberTheory.ShaFiniteness.Arch.Aut
public import OAI.NumberTheory.ShaFiniteness.Flags.ScaledRead
public import OAI.NumberTheory.ShaFiniteness.Flags.Simple
public import OAI.NumberTheory.ShaFiniteness.Tape.Blocks
public import OAI.NumberTheory.ShaFiniteness.Tape.Motion

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits EC NSA Pas Jets OAI.NumberTheory.HeckeWeil.AR Function

namespace Tape

variable {D : Script} {S : Square D} (t : Tape S)

/-- Port-invariant. -/
def Fresh {A : NSA.Obj.{0}} (p : HP D.S A) (X : t.Cut) : Prop :=
  ∀ ⦃f : D.R⦄, f.Rat D.n → f.Pure → OnPort p f → t.Stable f X

/-- An automorphism with gate support on bits I. -/
structure Auto (I : Set ℕ) (f : D.R) : Prop where
  good : f.Good D.n
  supp : f.Supported {g | g.On I}
  bij : Bijective (t.act f)

variable [FlagTheory.{1}] (m : Meter (F t.Cut))

inductive Recipe (I : Set ℕ) : t.Cut → Prop
  | top : Recipe I ⊤
  | bot : Recipe I ⊥
  | ray {z : Chamber} (hz : z.On I) (r : ℝ) : Recipe I (cut (m.eval z) r)
  | proj {f : D.R} (h : f.Good D.n) (hp : f.Pure) (hi : f * f = f) : Recipe I (t.act f).range
  | map {f} (h : t.Auto I f) {X} : Recipe I X → Recipe I ((t.act f).map X)
  | inf {X Y} : Recipe I X → Recipe I Y → Recipe I (X ⊓ Y)
  | sup {X Y} : Recipe I X → Recipe I Y → Recipe I (X ⊔ Y)

/-- Arch meter hypotheses. -/
structure Calibrated [t.Register] : Prop where
  action : m.action = t.motion
  tensor : m.Tensor
  cheap (a r) : t.Cheap (cut (m.dial a) r)
  inv (a r) : t.Sp (cut (m.dial a) r)

end Tape

open Param

namespace Jets.Workshop

variable {E : Geo} {u : Param} {D : ActData E u} {s : ℝ} (W : Workshop D s)

def label (N : ℕ) [NeZero N] : D.S ⟶ᵢ fixed (Fin N) :=
  icomp (bucket N _) (hpGet W.probe)

variable {S : Square D.script} [FlagTheory.{1}] (t : Tape S) [t.Register]

def offset (N : ℕ) [NeZero N] := t.offset (W.label N) (tilt N)

end Jets.Workshop

namespace Arch

variable [FlagTheory.{1}] {E : Geo} {u : Param} {D : ActData E u} {S : Square D.script}
    (t : Tape S) [t.Register] (m : Meter (F t.Cut)) (J : ArchKit D.arena)
    {s : ℝ} (W : Workshop D s) {M : Type} (l : Layout u M)

structure Seed (Y : F t.Cut) : Prop where
  source : ∃ (z : Chamber) (f : D.script.R), z.On l.y.bits ∧ t.Auto l.y.bits f ∧
    Y = warp (t.act f) (m.eval z)
  recipe_Y (r) : t.Recipe m l.y.bits (cut Y r)
  fresh_Y (r) : t.Fresh W.port (cut Y r)
  size_Y : size Y ≤ 2
  correlation : 1 ≤ pair (clip Y (-C0) C0) (m.f u l.y)
  absorb {α : Type} (q : M → α) (hq : Balanced (q ∘ l.mark)) (a : α → u.Γ) :
    let H := cadd Y (m.f u (q ∘ l.mark))
    dist (m.act (l.shift (a ∘ q)) H) H ≤ fog u
  testF (β : M → ℤ) (hβ : ∀ x, |β x| ≤ u.r) (x : u.Γ) :
    dist (warp (t.act (W.testF J l β x)) Y)
      (m.act (l.shift (fun i => β i • x)) Y) ≤ fog u

variable (N : ℕ) [NeZero N]

structure Prepared (Y Z : F t.Cut) : Prop extends Seed t m J W l Y where
  recipe_Z : ∃ I : Finset ℕ, Disjoint I l.mark.bits ∧ ∀ r, t.Recipe m I (cut Z r)
  fresh_Z (r) : t.Fresh W.port (cut Z r)
  simple : Simple Z
  cap : InCap (-C0) C0 Z
  close : dist Z (clip Y (-C0) C0) ≤ fog u
  height : spread t.ht Z ≤ s * u.L ^ 4
  testO (i : Fin u.cap) (β : M → ℤ) (hβ : ∀ x, |β x| ≤ u.r) :
    let H := cadd Z (W.offset t N)
    dist (warp (t.act (W.testO J l i β)) H) H ≤ 1 / u.P ^ (8 * A)

end Arch

class ArchTheory [FlagTheory.{1}] : Prop where
  prepare {E : Geo} {u : Param} {D : ActData E u} {S : Square D.script}
    (t : Tape S) [t.Valid] (m : Meter (F t.Cut)) (J : ArchKit D.arena)
    {s : ℝ} (W : Workshop D s) {M : Type} (l : Layout u M)
    (N : ℕ) [NeZero N] :
    t.Calibrated m → u.P ^ (100 * A) ≤ N →
      ∃ Y Z, Arch.Prepared t m J W l N Y Z

end OAI.NumberTheory.ShaFiniteness
