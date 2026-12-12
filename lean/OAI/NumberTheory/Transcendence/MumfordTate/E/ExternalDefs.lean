module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecExpression
public import OAI.NumberTheory.Transcendence.MumfordTate.E.ExpressionDefs

/-!
# Effective E on number codes

As in §A, we give also the algorithmic specification directly on
finite number codes. The problem list includes the final purely
étale subquotient step, specified by its two rational matrices
and the promise of compatibility with an integral action; see
`ExpressionDefs`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.E

open Matrix Effective.Codec

/-- Query to the algorithm. Only the expression input (including
number field), final flag, dimension data, integral vector and
degree bound are supplied: see `Request.input`. -/
structure Request (pp : Deep.PP) extends Problem where
  X : Sys K i
  fits : expr.Fits pp X
  u : Idx
  m : Idx
  ρ : GK K →* GL m ZHat
  j : Matrix i u ℚ
  q : Matrix m u ℚ
  flag : FinalFlag X ρ j q
  v : m → ℤ
  b : ℕ

variable {pp : Deep.PP}

def Request.input (r : Request pp) : Format :=
  r.toProblem.input ∧ₙ
  .nat r.u.label.n ∧ₙ .nat r.m.label.n ∧ₙ
  .matrix r.i.label r.u.label .rat r.j ∧ₙ
  .matrix r.m.label r.u.label .rat r.q ∧ₙ
  .vec r.m.label .int r.v ∧ₙ
  .nat r.b

/-- Orbit output: basis matrix, column-selection bits, multiplier,
list of residue vectors. -/
def Request.orbit (r : Request pp) : Format :=
  provide fun W : Summand r.m =>
    .matrix r.m.label r.m.label .int W.B.val ∧ₙ
    .vec r.m.label .bool (fun i => decide (i ∈ W.s)) ∧ₙ
    provide fun d : ℕ =>
      .nat d ∧ₙ
      require (OrbitCert r.ρ r.v W d) (
        provide fun (_ : NeZero d) =>
          provide fun l : List (r.m → ZMod d) =>
            require (∀ x, x ∈ orbitSpan r.ρ r.v ↔
              x ∈ W.over ZHat ∧ ZHat.mod d ∘ x ∈ l)
              (.list (.vec r.m.label (fun x => .nat x.val)) l))

/-- Equations output: integer encoding exceptional primes,
list of polynomial equations in matrix and inverse entries. -/
def Request.equations (r : Request pp) : Format :=
  provide fun t => provide fun l =>
    require (EquationsCert r.ρ r.b t l)
      (.nat t ∧ₙ .list (.poly (.prod .bool (r.m.label.prod r.m.label)) .int) l)

def Request.output (r : Request pp) : Format :=
  require (Conclusion r.ρ) (r.orbit ∧ₙ r.equations)

/-- External algorithm, via partial recursive functions. -/
structure External (pp : Deep.PP) : Prop where
  input (r : Request pp) : r.input.Admits
  algorithm : Effective.Codec.Algorithm (Request.input (pp := pp)) Request.output

end OAI.NumberTheory.Transcendence.MumfordTate.E
