module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.MarkedLines
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.Topology.Connected.PathConnected

/-!
# Generators at the auxiliary section

For *Arithmetic estimates* H, 10. Compare `IteratedPeriods.ArithmeticLineVariation`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Matrix Set _root_.Topology Filter

variable {T : Type} [TopologicalSpace T]

/-- Integral sections at the auxiliary section. Data read at markings;
for uniformity we use continuity (local constancy). -/
structure Bell (P : MarkedLines T) (I : Type) where
  Name : Type
  note : Name → P.Y → I → ℤ
  local_note (i) (y) (hy : y ∈ P.landing) :
    ∀ᶠ z in 𝓝 y, z ∈ P.landing → note i z = note i y

/-- Monodromy-spanning property at a point over the auxiliary section.
The fiber coordinates are those continued in the marking space.
Thus sections transported back along a path are read directly at the other end. -/
def Bell.SpansAt {P : MarkedLines T} {I : Type} (B : Bell P I) (y : P.Y) : Prop :=
  Submodule.span ℚ {v : I → ℚ | ∃ z ∈ P.landing, JoinedIn (P.fiber (P.base y)) y z ∧
    ∃ i : B.Name, v = fun j => (B.note i z j : ℚ)} = ⊤

def Bell.Spans {P : MarkedLines T} {I : Type} (B : Bell P I) : Prop :=
  ∀ y ∈ P.landing, B.SpansAt y

/-- Local system with generators. On the marking space the coordinates are fixed;
`change` between markings of one point encodes the descent. -/
structure MarkedBlock (P : MarkedLines T) (I : Type) [DecidableEq I] [Fintype I] where
  change : ∀ (x y : P.Y), P.co x = P.co y → GL I ℤ
  change_same (y) : change y y rfl = 1
  change_trans (x y z) (p q) :
    change x z (p.trans q) = change y z q * change x y p
  change_local (x y p) :
    ∀ᶠ a : P.Y × P.Y in 𝓝 (x, y), ∀ q, change a.1 a.2 q = change x y p
  gen : Bell P I
  dual : Bell P I
  spans : gen.Spans
  spans_dual : dual.Spans
  gen_move (i x y p) (h : x ∈ P.landing) :
    gen.note i y = (change x y p).val *ᵥ gen.note i x
  dual_move (i x y p) (h : x ∈ P.landing) :
    dual.note i y = ((change x y p)⁻¹).valᵀ *ᵥ dual.note i x

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
