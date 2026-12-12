module

public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Topology.Algebra.Group.Matrix
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs

/-!
# Punctured-line variations

A family of punctured complex lines with fixed base point zero carries
integral monodromy and a continuous mixed Hodge action. A path determines
the frame in which the Hodge action at its endpoint is expressed.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Matrix Groups

section WeightAdapted

variable {n : Type} [DecidableEq n] [Fintype n]
variable (hod : HT → GL n ℂ)

/-- The system recording only a Hodge action. No de Rham data. -/
def hodgeSystem : RSys ⊤ HT n := ⟨1, hod⟩

def hodgeF := (hodgeSystem hod).F id
def hodgeW := (hodgeSystem hod).W id

/-- A mixed Hodge action in nonpositive bidegrees, in coordinates adapted to weights. -/
structure IsWeightAdapted (wt : n → ℕ) : Prop where
  isMHS : (hodgeSystem hod).IsMHS id
  mem_W (w : ℤ) (v : n → ℂ) :
    v ∈ hodgeW hod w ↔ ∀ i, w < -(wt i : ℤ) → v i = 0
  F_one : hodgeF hod 1 = ⊥


end WeightAdapted

open Matrix Groups Filter Topology
open scoped unitInterval

variable {ι : Type}

/-- Moving punctures; finite configuration varying continuously. -/
structure PuncturedLineFamily (x : ι → ℂ) where
  U : Set (ι → ℂ)
  center : x ∈ U
  isOpen : IsOpen U
  m : ℕ
  pole : (ι → ℂ) → Fin m → ℂ
  simple (y) : y ∈ U → Function.Injective (pole y)
  not_zero (y) : y ∈ U → 0 ∉ Set.range (pole y)
  cont : ContinuousOn pole U

variable {x : ι → ℂ}

namespace PuncturedLineFamily

variable (B : PuncturedLineFamily x) (y : ι → ℂ)

def AvoidsPole (z : ℂ) : Prop :=
  y ∈ B.U ∧ z ∉ Set.range (B.pole y)

def Valid {a b : ℂ} (p : Path a b) : Prop :=
  ∀ t, B.AvoidsPole y (p t)

def IsBasedPath (p : C(I, ℂ)) : Prop :=
  p 0 = 0 ∧ ∀ t, B.AvoidsPole y (p t)

end PuncturedLineFamily

/-- Integral monodromy and continuous mixed Hodge actions.

`mon y p` uses forward transport on column vectors, so composing paths (in traversal
order) gives matrix multiplication in reverse order. `hod y p` uses the frame transported
along p: thus transporting around pq⁻¹ expresses vectors in the p-frame in terms of the
q-frame, and intertwines the two actions (p to q). -/
structure PuncturedLineVariation (B : PuncturedLineFamily x) (n : Type) [DecidableEq n] [Fintype n] where
  wt : n → ℕ
  mon : (ι → ℂ) → Path (0 : ℂ) 0 → GL n ℤ
  mon_mul (y) (p q : Path (0 : ℂ) 0) : B.Valid y p → B.Valid y q →
    mon y (p.trans q) = mon y q * mon y p
  mon_loc (y p) : B.Valid y p →
    ∀ᶠ z : (ι → ℂ) × Path (0 : ℂ) 0 in 𝓝 (y, p), mon z.1 z.2 = mon y p
  hod : (ι → ℂ) → C(I, ℂ) → HT → GL n ℂ
  continuous_hod : ContinuousOn (Function.uncurry hod) {z | B.IsBasedPath z.1 z.2}
  intertwine (y) {t} (p q : Path (0 : ℂ) t) :
    B.Valid y p → B.Valid y q → ∀ z,
      let M := GeneralLinearGroup.map (Int.castRingHom ℂ) (mon y (p.trans q.symm))
      M * hod y p.toContinuousMap z = hod y q.toContinuousMap z * M
  adapted (y p) : B.IsBasedPath y p → IsWeightAdapted (hod y p) wt

def PuncturedLineVariation.hodgeFiltration {B : PuncturedLineFamily x} {n : Type} [DecidableEq n] [Fintype n]
    (W : PuncturedLineVariation B n) (y : ι → ℂ) (p : C(I, ℂ)) :=
  hodgeF (W.hod y p)

end OAI.NumberTheory.Transcendence.IteratedPeriods
