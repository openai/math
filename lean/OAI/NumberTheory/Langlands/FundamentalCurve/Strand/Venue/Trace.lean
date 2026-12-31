module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
public import OAI.NumberTheory.Langlands.TimeGroup.Scale

/-! Coherent length laws for a single axis. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand

open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

namespace Venue

variable (D : Venue L)

/-- Evaluated length at point x (defined using chosen sample; laws assert
it reads correctly on all evaluations). -/
def trace (x : L.Pt) (M : L.H.C) (s : ℝ) : ℝ :=
  (D.eye x).trace ((realizer L).c M) s

def slope (x : L.Pt) (M : L.H.C) (s : ℝ) : ℝ :=
  (D.eye x).slope ((realizer L).c M) s

/-- Extended L/s on nongeneric points. -/
def normalized (x : L.Pt) (M : L.H.C) (s : ℝ≥0∞) : ℝ :=
  if s = ∞ then L.H.rk M
  else if s = 0 then x M
  else D.trace x M s.toReal / s.toReal

def normalizedFull (x : Point L.H) (M : L.H.C) (s : ℝ≥0∞) : ℝ :=
  open Classical in
    if h : ¬ x.IsGeneric then D.normalized ⟨x,h⟩ M s else L.H.rk M

/-- Total evaluated loss. -/
def total (x : L.Pt) (M : L.H.C) : ℝ≥0∞ :=
  (D.eye x).loss ((realizer L).c M)

structure Reads : Prop where
  read {V} (h : Cell V) (e : (D.spot V).Eval) (M) (s) :
    D.trace (D.inlet V e) M s = e.trace ((realizer L).c M) s
  scale (x : L.Pt) (z : L.Z) (M) (s) :
    D.trace x ((L.D.translate false z).c M) (z.scale * s) =
      z.scale * D.trace (z • x) M s

structure Heights : Prop extends D.Reads where
  right (x M s) : ContinuousWithinAt (D.slope x M) (Ici s) s
  nonneg (x M s) : 0 ≤ D.slope x M s
  anti (x M) : Antitone (D.slope x M)
  integral (x M) {s} (hs : 0 ≤ s) : D.trace x M s = ∫ t in 0..s, D.slope x M t
  derivative (x M) {s} (hs : 0 ≤ s) : HasDerivWithinAt (D.trace x M) (D.slope x M s) (Ici s) s
  at_zero (x M) : D.slope x M 0 = x M
  mul (x M N s) : D.slope x (M ⊗ₒ N) s = D.slope x M s * D.slope x N s
  slope_borel (M) : Measurable (fun p : L.Pt × ℝ => D.slope p.1 M p.2)
  continuous_trace (M) : Continuous (fun p : L.Pt × ℝ => D.trace p.1 M p.2)

structure Endpoints : Prop where
  normalized (M) : Continuous (fun p : Point L.H × ℝ≥0∞ => D.normalizedFull p.1 M p.2)

structure Pairing : Prop where
  eqn (M N : L.H.C) [IsTorsion M] [IsTorsion N] :
    ENNReal.ofReal (L.H.deg (M ⊗ₒ N)) =
      ∫⁻ x, (∫⁻ t in Ici 0, ENNReal.ofReal (D.slope x M t * D.slope x N t)) ∂eta L

end Venue

end OAI.NumberTheory.Langlands.FundamentalCurve.Strand
