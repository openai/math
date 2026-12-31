module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Compact
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
public import OAI.NumberTheory.Langlands.Place.RatEquiv
public import OAI.NumberTheory.Langlands.FundamentalCurve.Gauge
public import OAI.NumberTheory.Langlands.TimeGroup.Scale

/-!
# Compact-place orbits at Lie or full level

fc:orb:windows (coherent lengths); fc:orb:stabilizers (evaluation law assertion).
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open _root_.MeasureTheory

namespace Tower.Level

open MeasureTheory.Langlands

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}

/-- Evaluation law, calibration and trace. -/
class CompactLaws (L : T.Level) : Prop where
  [nonempty : Nonempty L.CompactPt]
  open_ptOrbit (x : L.Pt) : IsOpen (MulAction.orbit L.Z x)
  wandering {x : L.Pt} (h : ¬ IsCompact (MulAction.orbit L.Z x))
      (z : L.Z) : z • x = x → z = 1
  label_eq (x y : L.CompactPt) : x.label = y.label ↔ ∃ z : L.Z, z • x = y
  times (x : L.CompactPt) (t : ℝ) :
    t ∈ (Place.ratEquiv.symm x.label).times ↔ ∃ z : L.Z, z • x = x ∧ z.1.toAdd = t
  point_compactPt (v) (e) : (L.compactPt v e).point = L.tangent e
  label_compactPt (v) (e) : (L.compactPt v e).label = v
  continuous_compactPt (v) : Continuous (L.compactPt v)
  compactPt_eval (x : L.CompactPt) : L.compactPt x.label x.eval = x
  map_compactLaw_smul (v) (z : L.Z) : (L.compactLaw v).map (z • ·) = L.compactLaw v
  trace_compactPt (v) (e : (B.compact v).Eval) (X) (t) :
    (L.compactPt v e).trace X t = e.trace ((L.horiz false).realize.c X) t
  trace_translate (x : L.CompactPt) (z : L.Z) (X) (t) :
    x.trace ((L.D.translate false z).c X) (z.scale * t) = z.scale * (z • x).trace X t
  continuous_trace (X) :
    Continuous fun p : L.CompactPt × ℝ => p.1.trace X p.2
  slope_zero (x : L.CompactPt) (X) : x.slope X 0 = x.point X
  tight (v) {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ∃ g : Gauge L.H, g.Tight (L.horiz false).realize.toTMap (B.compact v) s t

attribute [instance] CompactLaws.nonempty
attribute [simp] CompactLaws.label_compactPt CompactLaws.compactPt_eval CompactLaws.slope_zero

namespace CompactPt
export CompactLaws (label_eq times compactPt_eval trace_translate slope_zero)
end CompactPt

export CompactLaws (open_ptOrbit point_compactPt label_compactPt continuous_compactPt
  map_compactLaw_smul trace_compactPt continuous_trace tight wandering)

/-- Use continuity of the orbit parametrization to write its law as a pushforward. -/
theorem compactLaw_eq_map (L : T.Level) [L.CompactLaws] (v : Option Nat.Primes) :
    L.compactLaw v = (B.compact v).law.map (L.compactPt v) := by
  rw [compactLaw_eq, mapOrZero_eq_map (L.continuous_compactPt v).measurable.aemeasurable]

/-- Long-window convergence. -/
class LongWindow (L : T.Level) : Prop where
  trace_atTop (X) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in Filter.atTop, ∀ x : L.CompactPt, |x.trace X t / t - L.H.rk X| < ε

export LongWindow (trace_atTop)

end Tower.Level

class HaveCompact : Prop where
  coprime (B : Base) [B.Valid] : Pairwise (fun v w => (B.compact v).Coprime (B.compact w))
  weight (B : Base) [B.Valid] (v) : (B.compact v).weight = 1
  laws {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    (L : T.Level) : L.CompactLaws

class HaveLongWindow : Prop extends HaveCompact where
  long {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    (L : T.Level) : L.LongWindow

attribute [instance] HaveCompact.laws HaveLongWindow.long

end OAI.NumberTheory.Langlands.FundamentalCurve
