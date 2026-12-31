module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Voice

/-!
# Price on links
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac

variable {N : Ac.{0}} {P : Palette N}

/-- Extend an interface by fresh anchors. -/
abbrev Machine.plus (m : Machine P) (A : Shape) := m.grow (fstA m.A A)

abbrev Machine.Emb.plus (m : Machine P) (A : Shape) :
    m.Emb (m.plus A) := ⟨_, .refl _⟩


open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix
variable [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d l : Machine D.P} {E F G : N} {A : Shape}

open scoped NNReal

namespace Voice
variable (V : Voice D)

/-- The quote at a state providing query anchors. -/
def tune (i : (m.plus A).Emb n) (p : V.Air A) (t : ℝ) (J : CutTilt (Rule m E)) :=
  V.report ((Machine.Emb.plus m A).trans i) p ((sndA ..).trans i.a) t J

open Classical in
/-- Query-independent pressure on a link per unit scene total. -/
def price (X : M.Sq m.A.pos) (z : M.Rect m.A.pos Unit) (t : ℝ) (J : CutTilt (Rule m E)) :=
  Classical.epsilon fun u => ∃ A Y, ∃ p : V.Air A,
    D.Legal (m.plus A) Y ∧ Y.toBlocks₁₁ = X ∧ Y.toBlocks₁₂ * V.col p = z ∧
    ∃ n, ∃ i : (m.plus A).Emb n, D.At i Y ∧ V.tune i p t J = u

end Voice

def tariff (J : CutTilt (Rule m E)) (X : M.Sq m.A.pos) :=
  (J.map fun j => (j.1 : ℝ) * D.mass j.2 X).sum

namespace Voice
variable (V : Voice D)

structure Priced : Prop where
  consistent {m : Machine D.P} {E : N} (J : CutTilt (Rule m E)) {A : Shape} {Y}
      (p : V.Air A) (t : ℝ) {n} (i : (m.plus A).Emb n) :
    J.Uses D.Formula → D.Legal (m.plus A) Y → D.At i Y →
    V.price Y.toBlocks₁₁ (Y.toBlocks₁₂ * V.col p) t J = V.tune i p t J
  /-- A simultaneous drop estimate. -/
  change {m : Machine D.P} {E : N} (J : CutTilt (Rule m E))
      {X Y : M.Sq m.A.pos} {z w : M.Rect m.A.pos Unit} {t s : ℝ} (C : M.Sq Unit) :
    J.Uses D.Formula → D.Legal m X → D.Legal m Y →
    M.PSD (M.attach (Y-X) (w-z) C) → t-s = M.rent C →
      V.price X z t J - V.price Y w s J ∈
        Set.Icc 0 (len N E * (max t 0 - max s 0) + (tariff J X - tariff J Y))

end Voice

class PriceTheorem : Prop where
  priced {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
    {M : ModeAlg} {D : Arc M N} {V : Voice D} :
    V.Audible → V.Priced

end OAI.NumberTheory.Langlands.FundamentalCurve.Var
