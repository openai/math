module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Presentation
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Arc
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.FormalFlags.Framed

/-!
# Ordering transverse filtrations

Per L17871–98: `Request` pairs a compatibly presented system at the
generic point and a filtration. `Request.Valid` asks that it be a descending
exhaustive separated filtration transverse for the connection. We test
on all derivations over ℚ (for the differential-form criterion see
`FiltrationOrderLaws`). `Request.Fill` spreads the data.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems

open FormalFlags Matrix Filter

variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ ℂ}
  {n : Type} [DecidableEq n] [Fintype n]

/-- Hodge filtration at the generic point in de Rham coordinates.
`X.ok` gives soundness via `HodgeEstimate`. -/
def Slot.flag (X : Slot p K n) : ModuleFlag K n := X.P.dFlag X.D.val

/-- A requested system and filtration in de Rham coordinates. -/
structure Request (K : IntermediateField ℚ ℂ) (n : Type) [DecidableEq n] [Fintype n] where
  X : Slot 2 K n
  F : ModuleFlag K n

namespace Request

def hodge (X : Slot 2 K n) : Request K n := ⟨X, X.flag⟩

structure Valid (Q : Request K n) : Prop where
  good : Q.F.Good
  transverse (d : Derivation ℚ K K) (i : ℤ) :
    ∀ v ∈ Q.F i, (d ∘ v) + (Q.X.matrix d *ᵥ v) ∈ Q.F (i - 1)

/-- Spreading. Rather than use fractions, we use an invertible frame on the spread. -/
structure Fill (Q : Request K n) (D : Desk K) where
  le : Q.X.D ≤ D
  frame : GL n D.A
  level : n → ℤ
  encodes : Q.F = framed (frame.val.map D.val) level

variable {D : Desk K} {Q : Request K n}

def Fill.panel (g : Q.Fill D) : Panel 2 D n := Q.X.on g.le

/-- At a marked point on the spread, in Betti coordinates. -/
def Fill.active (g : Q.Fill D) (x : D.Mark) : ModuleFlag ℂ n :=
  framed ((g.panel.P x).val * g.frame.val.map (D.eval x)) g.level

end Request

open KaehlerDifferential

/-- Criterion at a generic point, with function field `k`: the connection
of each filtered vector is a sum of products of a vector in the preceding
step and a differential. -/
def Slot.Decreases {k : Type} [Field k] [CharZero k]
    (k₀ : Type) [Field k₀] [CharZero k₀] [Algebra k₀ k]
    (X : Slot p K n) (x : X.D.A →+* k) (F : ModuleFlag k n) : Prop :=
  let nabla (v : n → k) (i : n) : Ω[k⁄k₀] :=
    KaehlerDifferential.D k₀ k (v i) +
      ∑ j, v j • KaehlerDifferential.map ℚ k₀ k k (forms x (X.P.conn i j))
  ∀ j : ℤ, ∀ v ∈ F j, nabla v ∈ Submodule.span k
    {w | ∃ u ∈ F (j - 1), ∃ η : Ω[k⁄k₀], w = fun i => u i • η}

/-- At a point the transversality criterion of *Arithmetic estimates* L17878 is automatic. -/
def Request.Fixed : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (n : Type) [DecidableEq n] [Fintype n] (Q : Request K n), Q.F.Good → Q.Valid

class FiltrationOrderLaws : Prop where
  fixed : Request.Fixed
  good {n : Type} [Fintype n] {k : Type} [Field k] (F : ModuleFlag k n) :
    F.Good ↔ Antitone F ∧ iSup F = ⊤ ∧ iInf F = ⊥
  valid {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]
      {k : Type} [Field k] [CharZero k]
      (k₀ : Type) [Field k₀] [CharZero k₀] [Algebra.IsAlgebraic ℚ k₀] [Algebra k₀ k]
      (Q : Request K n) (F : ModuleFlag k n) (x : Q.X.D.A →+* k) (ι : k →+* K) :
    ι.comp x = Q.X.D.val → Q.F = F.vecScale ι →
    (Q.Valid ↔ F.Good ∧ Q.X.Decreases k₀ x F)
  hodge {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]
      (X : Slot 2 K n) :
    (Request.hodge X).Valid
  hodge_active {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]
      {Q : Request K n} {D : Desk K} (g : Q.Fill D) :
    Q.F = Q.X.flag → ∀ x : D.Mark, g.active x = (g.panel.fiber x).F
  active_ext {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]
      {Q : Request K n} {D D' : Desk K} (g : Q.Fill D) (g' : Q.Fill D') (h : D ≤ D') :
    ∀ x : D'.Mark, g'.active x = g.active ((Desk.arrow h).lift x)
  projector {K : IntermediateField ℚ ℂ} {n : Type} [DecidableEq n] [Fintype n]
      {Q : Request K n} {D : Desk K} (g : Q.Fill D) (i : ℤ) (e : Matrix n n D.A) :
    IsIdempotentElem e → Q.F i = (e.map D.val).mulVecLin.range →
    ∀ x : D.Mark,
      g.active x i = ((g.panel.P x).val * e.map (D.eval x)).mulVecLin.range

end OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems
