module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Machine
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab
public import OAI.NumberTheory.Langlands.Cube.Core

/-!
# Tester programs

Primitive matrix traffic, pulse and cube declarations, generating a tester.
A program is a purely syntactic prescription; along with it come automatically
the category of admissible packets and matrix classes, and the test. Separately
one can give readings validating such a program, in the spirit of verifying a set
of generators and relations.

Papers 4 and 5, `comparison-models` onward.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

variable {I : Type} {n : ℕ}

open Cube

/-- Raw diagram of an n-cube, before any commutation requirements. -/
structure Board (M : Machine I) (D : Type) (n : ℕ) where
  obj : Vtx n → Sheet M.N D
  map : ∀ {s t}, s ≤ t → MX M (obj s).box (obj t).box

namespace Board

variable {M : Machine I} {D : Type}

/-- Commutation requirement. -/
structure Comm (U : UFrame I) (X : Board M D n) : Prop where
  id (s) : (X.map (le_refl s)).Same U (MX.id _ _)
  seq {s t u} (h : s ≤ t) (k : t ≤ u) :
    ((X.map h).seq (X.map k)).Same U (X.map (h.trans k))

variable [AddCommGroup D]

@[instance_reducible]
def wl (p : Sheet M.N D) (X : Board M D n) : Board M D n where
  obj s := p * X.obj s
  map h := (X.map h).wl p.box

end Board

/-- Program data.

* `ok`: packets
* `inv`: matrices to invite (`false` = include, `true` = include and identify with zero)
* `cube`: primitive cubes to make acyclic (the program only acts on such a
  request if the cube vertices are packets, it commutes and its matrices pass).
  This includes pulses, i.e., 1-cubes specifying maps to be inverted.

There is also a labeling `lab` and cone for the resulting test. The parameters
are the machine and ultrafilter, the yaw type and the label coordinate type. -/
structure Program (M : Machine I) (U : UFrame I) (D ι : Type) where
  ok : Sheet M.N D → Prop
  inv : Bool → (p q : Sheet M.N D) → MX M p.box q.box → Prop
  cube : {n : ℕ} → Board M D n → Prop
  lab : Entry I D → ι → ℚ
  cone : Lab ι

namespace Program

variable {M : Machine I} {U : UFrame I} {D ι : Type}
  (P : Program M U D ι)

structure Packet where
  val : Sheet M.N D
  ok : P.ok val

variable [AddCommGroup D]

/-- Generated traffic on packets. Only used where the endpoints are ok. -/
inductive Go : Bool → (p q : Sheet M.N D) → MX M p.box q.box → Prop where
  | invited {b p q f} : P.inv b p q f → Go b p q f
  | soft {p q f} : Go true p q f → Go false p q f
  | id (p) : Go false p p (MX.id _ _)
  | zero {b p q f} : f.Same U 0 → Go b p q f
  | add {b p q f g} : Go b p q f → Go b p q g → Go b p q (f + g)
  | smul {b p q f} (c : ℚ) : Go b p q f → Go b p q (c • f)
  | seq {b c p q r f g} : P.ok q → Go b p q f → Go c q r g → Go (b || c) p r (f.seq g)
  | wl {b p q f r} : P.ok p → P.ok q → P.ok r → Go b p q f →
      Go b (r * p) (r * q) (f.wl r.box)

/-- Passing raw cube. -/
structure Runs (X : Board M D n) : Prop where
  ok : ∀ s, P.ok (X.obj s)
  go {s t} (h : s ≤ t) : P.Go false (X.obj s) (X.obj t) (X.map h)
  comm : X.Comm U

/-- Generated cubes (require terminal vertices ok separately). -/
inductive Tile : Board M D n → Prop where
  | root {X} : P.Runs X → P.cube X → Tile X
  | wl {X p} : P.Runs X → P.ok p → Tile X → Tile (X.wl p)

end Program

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
