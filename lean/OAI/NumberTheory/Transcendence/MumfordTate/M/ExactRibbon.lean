module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactJourney
public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactFront

/-!
# The archimedean structure of a measurement

Coordinates on the extension are indexed by `F ⊕ n`, in both the
integral Betti frame and the algebraic de Rham frame.
We use standard sequence matrices inclusion (`first`) and projection
(`last`). On the given quotient, our projected de Rham frame is
the given frame. On Betti, the matrix `basis` maps projected
basis vectors into the given rational coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Matrix Curves RH Polynomial Groups

variable {B : L.Base} {F m n I : Type}
  [DecidableEq F] [Fintype F] [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

def first (B : L.Base) (F n : Type) [DecidableEq F] :
    Strand B F (F ⊕ n) where
  b := matInl F n ℤ
  d := matInl F n B.line.R

def last (B : L.Base) (F n : Type) [DecidableEq n] :
    Strand B (F ⊕ n) n where
  b := matSnd F n ℤ
  d := matSnd F n B.line.R

/-- Constant journey for the given period in the new Betti lattice basis. -/
def constant (B : L.Base) (Ω : GL n ℂ) (G : GL n ℚ) : Journey B n where
  mon _ := 1
  P _ := Ω * GeneralLinearGroup.map (algebraMap ℚ ℂ) G

structure Ribbon (B : L.Base) (n F : Type)
    [DecidableEq n] [Fintype n] [DecidableEq F] [Fintype F] (I : Type)
    extends Front B n F I where
  P : Route B → GL (F ⊕ n) ℂ
  N : Matrix (F ⊕ n) (F ⊕ n) ℚ[X]

/-- Rational Taylor expansion valid in the limit along paths in
the cusp disk. -/
structure Taylor (f : Route B → n → ℂ) (s : n → PowerSeries ℚ) : Prop where
  denom (j) : L.PSDenom (s j)
  matches_cusp :
    ∃ d : ℝ, 0 < d ∧ ∀ x : B.plane, ‖(x : ℂ)‖ < d →
    ∀ p : Path B.anchor x, B.InCusp p →
      ∀ j, HasSum (fun k => ((PowerSeries.coeff k (s j) : ℚ) : ℂ) * (x : ℂ)^k)
        (f ⟨_, .mk p⟩ j)

namespace Front

variable (M : Front B n F I)

def readC (i : I) (j : F ⊕ n) : ℂ := M.read i j

def writeC (i : I) : F → ℂ :=
  ((2 * Real.pi * Complex.I)⁻¹ ^ M.twist i) • (algebraMap ℚ ℂ ∘ M.write i)

def pad (i : I) : F ⊕ n → ℂ :=
  Sum.elim (M.writeC i) 0

/-- Reader composed with monodromy (i.e., transported along the inverse). -/
def readMove (p : I × B.Loop) : F ⊕ n → ℚ :=
  (algebraMap ℤ ℚ ∘ M.read p.1) ᵥ* (M.mon p.2).map (algebraMap ℤ ℚ)

def writeMove (p : I × B.Loop) : F → ℂ :=
  ((M.mon p.2).map (algebraMap ℤ ℂ)).toBlocks₁₁ *ᵥ M.writeC p.1

structure Spans : Prop where
  ne (i) : M.read i ∘ Sum.inl ≠ 0
  readers : Submodule.span ℚ (Set.range M.readMove) = ⊤
  writers : Submodule.span ℂ (Set.range M.writeMove) = ⊤

structure CuspFixed : Prop where
  reader (p : Path B.anchor B.anchor) (hp : B.InCusp p) (i) :
    M.read i ᵥ* M.mon (.mk p) = M.read i
  writer (p : Path B.anchor B.anchor) (hp : B.InCusp p) (i) :
    (M.mon (.mk p)).map (algebraMap ℤ ℂ) *ᵥ M.pad i = M.pad i

end Front

namespace Ribbon

variable (R : Ribbon B n F I)

def E : Journey B (F ⊕ n) where
  mon := R.mon
  P := R.P

/-- Reader as horizontal dual section. -/
def reader (i : I) (r : Route B) : F ⊕ n → ℂ :=
  R.readC i ᵥ* (R.P r)⁻¹.val

/-- Writer as horizontal section, displaying it in E. -/
def writer (i : I) (r : Route B) : F ⊕ n → ℂ :=
  (R.P r).val *ᵥ R.pad i

/-- Data before addressing monodromy and residue normalization. -/
structure Shape (Ω : GL n ℂ) : Prop where
  travels : R.E.Travels
  runs : R.E.Runs (finiteConn B R.N)
  quotient : (last B F n).Connects R.E (constant B Ω R.basis)
  spans : R.Spans
  reader (i) : ∃ s, Taylor (R.reader i) s
  writer (i) : ∃ s, Taylor (R.writer i) s

structure HorizontalSections : Prop where
  support (i r) : R.writer i r ∘ Sum.inr = 0
  reader (i) : HasD (R.reader i) (fun r => R.reader i r ᵥ* r.conn R.N)
  writer (i) : HasD (R.writer i) (fun r => -(r.conn R.N *ᵥ R.writer i r))

end Ribbon

/-- Inclusions on the extension along a given map on the quotient. -/
def includeBoth (B : L.Base) (F : Type) [DecidableEq F]
    (Z : Subbasis m n) (d : Matrix n m ℚ) :
    Strand B (F ⊕ m) (F ⊕ n) where
  b := fromBlocks 1 0 0 Z.push
  d := fromBlocks 1 0 0 (d.map (algebraMap ℚ B.line.R))

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
