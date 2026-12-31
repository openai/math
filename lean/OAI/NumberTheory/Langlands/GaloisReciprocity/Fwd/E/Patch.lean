module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Heating
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Cue

/-! Patching physical cue readings on all visits. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch _root_.Filter
open scoped _root_.Topology

variable {P : Seed} {I : Type} {U : UFrame I}

variable {f : Farm P U} {y : f.State} {v : Visit y} {n : ℕ}

open Gr

/-- A reading perturbation to tolerance ε in velocity. -/
structure Tween (v : Visit y) (d e : v.Movie) (ε : ℝ) : Prop where
  star : Star U d
  star' : Star U e
  vel {A : Type} [CompleteLattice A] [Ranked A] (g : GradeAccess v.Air A)
    {b : I → Bins} {Y : v.Movie} :
    Located U Y v.anchor → g.Tuned U Y b → dist (g.vel d) (g.vel e) ≤ ε

/-- Patch to one contour level, at the indicated relative price and error. -/
def Cue.Patched (q : Cue y) (B : I → Box) (x ε C : ℝ) :=
  ∃ script : ∀ i, (f i).g.Addr → (f i).g.S.Flag (y i).room,
    (∀ᶠ i in U.f, (f i).g.Stub (B i)
      (((f i).g.scene ((f i).g.box .low (B i))).draw (script i) |>.ge x) ε C) ∧
    ∀ v : Visit y, v.Good → ∀ a : v.Addr, Tween v (q.sound v a)
      (fun i => (v.stage i).draw (script i ∘ a i)) ε

def Patched (y : f.State) :=
  ∀ q : Cue y, q.Valid → ∀ (x : ℝ), ∀ ε > 0, ∃ C > 0,
    ∀ B, f.s.Mid B → q.Patched B x ε C

class Patch : Prop where
  get {P : Seed} {I : Type} {U : UFrame I} {f : Farm P U} :
    f.Healthy → f.Heated → ∀ y : f.State, Patched y

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
