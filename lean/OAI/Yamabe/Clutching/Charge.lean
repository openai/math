module

public import OAI.Yamabe.Clutching.CharacteristicForms
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Manifolds.Tube.Gluing
public import OAI.Yamabe.Manifolds.Tube.Covers
public import OAI.Yamabe.Manifolds.Tube.CollarOrientation
import OAI.Yamabe.Manifolds.Orientation.IntegralLinearity
import OAI.Yamabe.Manifolds.Orientation.Integral
import OAI.Yamabe.Manifolds.Orientation.Stokes
import OAI.Yamabe.Manifolds.Tube.Basic
import OAI.Yamabe.Manifolds.Bundle.ConnectionRegularity
import OAI.Yamabe.Manifolds.Bundle.ConnectionExistence

namespace OAI

/-!
Charge invariance and relative formulas. We integrate both
transgression identities and use Stokes. Then charge can be
computed with any connection, so in particular it is invariant under
bundle isomorphisms.
-/

public section
noncomputable section

set_option maxSynthPendingDepth 8

namespace Yamabe.Clutching

open Manifolds Monopole Set
open scoped Yamabe.NormedInstances

venues X E
venues Y F

variable [CompactSpace X] [CompactSpace Y] [Boundaryless Y]
variable {o : Orientation X} {p : Orientation Y}
  {B : Bundle X AdjointGaugeGroup} {A A₀ A₁ A₂ : Connection X AdjointGaugeGroup}

theorem intable_chernWeil (hd : Module.finrank ℝ E = 4) (ho : o.Regular)
    (hB : B.Regular ⊤) (hA : B.SmoothConnection 1 A) (i) :
    o.IntegrableForm univ (chernWeil B A i) :=
  ho.integrableForm_of_compactSpace hd (smoothSection_chernWeil hB hA i)

theorem intable_chernSimons (hd : Module.finrank ℝ E = 3) (ho : o.Regular)
    (hB : B.Regular ⊤) (h0 : B.SmoothConnection 1 A₀) (h1 : B.SmoothConnection 1 A₁) (i) :
    o.IntegrableForm univ (chernSimons B A₀ A₁ i) :=
  ho.integrableForm_of_compactSpace hd (smoothSection_chernSimons hB h0 h1 i)

private theorem intF_chernWeil_sub (hd : Module.finrank ℝ E = 4) (ho : o.Regular)
    (hB : B.Regular ⊤) (h0 : B.SmoothConnection 2 A₀) (h1 : B.SmoothConnection 2 A₁) (i) :
    o.integralForm univ (chernWeil B A₁ i) - o.integralForm univ (chernWeil B A₀ i) =
      o.integralForm univ (exteriorDerivative (chernSimons B A₀ A₁ i)) := by
  rw [dr_chernSimons hB h0 h1,
    Orientation.integralForm_sub (intable_chernWeil hd ho hB (h1.of_le one_le_two) i)
      (intable_chernWeil hd ho hB (h0.of_le one_le_two) i)]

private theorem factor_ne_zero : -8 * Real.pi^2 ≠ 0 :=
  mul_ne_zero (by norm_num) (pow_ne_zero _ Real.pi_ne_zero)

theorem intF_chernWeil_boundary (hd : Module.finrank ℝ E = 4) (he : Module.finrank ℝ F = 3)
    (ho : o.Regular) (_hp : p.Regular) {t : Tube X Y}
    (ht : t.Regular) (hc : t.Covers) (hpos : t.Oriented o p)
    (hB : B.Regular ⊤) (h0 : B.SmoothConnection 2 A₀) (h1 : B.SmoothConnection 2 A₁) (i) :
    o.integralForm univ (chernWeil B A₁ i) - o.integralForm univ (chernWeil B A₀ i) =
      t.side.boundarySign * p.integralForm univ
        (chernSimons (B.pull t.centralSlice) (Connection.pull t.centralSlice A₀) (Connection.pull t.centralSlice A₁) i) := by
  rw [intF_chernWeil_sub hd ho hB h0 h1,
    chernSimons_pull (ht.smooth_centralSlice.of_le le_top) hB (h0.of_le one_le_two) (h1.of_le one_le_two)]
  exact t.stokes hd he ho ht hc hpos (smoothSection_chernSimons hB h0 h1 i) (.of_compactSpace _)

variable [Boundaryless X]

theorem intF_chernSimons_triangle (hd : Module.finrank ℝ E = 3) (ho : o.Regular)
    (hB : B.Regular ⊤) (h0 : B.SmoothConnection 1 A₀) (h1 : B.SmoothConnection 1 A₁) (h2 : B.SmoothConnection 1 A₂) (i) :
    o.integralForm univ (chernSimons B A₀ A₁ i) + o.integralForm univ (chernSimons B A₁ A₂ i) =
      o.integralForm univ (chernSimons B A₀ A₂ i) := by
  have h01 := intable_chernSimons hd ho hB h0 h1 i
  have h12 := intable_chernSimons hd ho hB h1 h2 i
  have h02 := intable_chernSimons hd ho hB h0 h2 i
  have hv : ((1 : VectorBundle X ℝ).forms 2).SmoothSection 1 (cornerTransgression A₀ A₁ A₂ i) :=
    fun x => vw_cornerTransgression (mem_univ x) uniqueDiffOnLeaves_univ (hB x) (h0 x) (h1 x) (h2 x) i
  have hdcorner : exteriorDerivative (cornerTransgression A₀ A₁ A₂ i) = chernSimons B A₀ A₁ i + chernSimons B A₁ A₂ i - chernSimons B A₀ A₂ i :=
    funext fun x => drW_cornerTransgression (mem_univ x) uniqueDiffOnLeaves_univ (hB x) (h0 x) (h1 x) (h2 x) i
  rw [← Orientation.integralForm_add h01 h12, ← sub_eq_zero, ← Orientation.integralForm_sub (h01.add h12) h02,
      ← hdcorner]
  exact Orientation.stokes_zero hd ho hv (.of_compactSpace _)

/-- Charge is computed by any regular connection. -/
theorem charge_formula (hd : Module.finrank ℝ E = 4) (ho : o.Regular)
    (hB : B.Regular ⊤) (hA : B.SmoothConnection 2 A) (i) :
    (-8 * Real.pi^2) * charge o B i = o.integralForm univ (chernWeil B A i) := by
  have hD : B.SmoothConnection 2 B.defaultConn := hB.smoothConnection_defaultConn.of_le le_top
  rw [charge, mul_div_cancel₀ _ factor_ne_zero, ← sub_eq_zero,
    intF_chernWeil_sub hd ho hB hA hD]
  exact Orientation.stokes_zero hd ho (smoothSection_chernSimons hB hA hD i) (.of_compactSpace _)

/-- Isomorphism invariance. -/
theorem charge_eq_of_smoothBundleMap (hd : Module.finrank ℝ E = 4) (ho : o.Regular)
    {B' : Bundle X AdjointGaugeGroup} {u : X → AdjointGaugeGroup}
    (hB : B.Regular ⊤) (hB' : B'.Regular ⊤) (hu : B.SmoothBundleMap B' 3 u) :
    charge o B = charge o B' := by
  have hD : B.SmoothConnection 2 B.defaultConn := hB.smoothConnection_defaultConn.of_le le_top
  have hD' := hD.gauge (hB.of_le le_top) (hB'.of_le le_top) hu
  funext i
  apply mul_left_cancel₀ factor_ne_zero
  rw [charge_formula hd ho hB hD, charge_formula hd ho hB' hD',
    chernWeil_gauge hB hB' (hu.of_le (by decide)) (hD.of_le one_le_two)]

theorem charge_pull (hd : Module.finrank ℝ E = 4) (he : Module.finrank ℝ F = 4)
    (ho : o.Regular) (hp : p.Regular) (hB : B.Regular ⊤)
    {f : Y → X} (hf : Smooth ⊤ f) (hbij : Function.Bijective f) (hpos : p.PreservesOrientation o f) :
    charge p (B.pull f) = charge o B := by
  have hD : B.SmoothConnection 2 B.defaultConn := hB.smoothConnection_defaultConn.of_le le_top
  have hD' := hD.pull (hf.of_le le_top) (hB.of_le le_top)
  funext i
  apply mul_left_cancel₀ factor_ne_zero
  rw [charge_formula hd ho hB hD, charge_formula he hp (hB.pull hf) hD',
    chernWeil_pull (hf.of_le le_top) hB (hD.of_le one_le_two),
    hpos.integralForm_pullForm he hd (hf.of_le le_top) hbij]

end Yamabe.Clutching

end
end
end OAI
