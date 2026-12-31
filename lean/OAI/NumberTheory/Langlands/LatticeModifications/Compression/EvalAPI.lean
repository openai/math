module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.OK
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Limit
public import OAI.NumberTheory.Langlands.EN.EvalGood
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# API: compression with evaluations
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN MeasureTheory

variable {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω]
  {w : ℝ} {H : Geo finiteKit} {μ : Measure Ω} {fiber : Ω → Geo finiteKit}
  {reg : ∀ {A}, State H A → Prop}
  {eval : ∀ ω {A}, State H A → State (fiber ω) A}

/-- Common hypotheses. Also assume compact Borel and probability
positive on open sets. -/
structure EvalSetup (w : ℝ) (H : Geo finiteKit) (μ : Measure Ω) (fiber : Ω → Geo finiteKit)
    (reg : ∀ {A}, State H A → Prop)
    (eval : ∀ ω {A}, State H A → State (fiber ω) A) : Prop
    extends EvalGood H μ fiber (@reg) (@eval) where
  good : Good H w
  good_fiber (ω) : Good (fiber ω) w
  common : ∃ H₀, Basic H₀ w ∧ IsCone H₀ ∧
    ∃ (C : Clear H₀) (f : Solar H₀ H) (g : ∀ ω, Solar H₀ (fiber ω)),
      C.Preserved f ∧ (∀ ω, C.Preserved (g ω)) ∧
      (∀ A (z : State H₀ A), reg (f z) ∧ ∀ ω, eval ω (f z) = g ω z)

variable [CompactSpace Ω] [BorelSpace Ω] [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
  {ι B : Type} [Fintype ι] [AddCommGroup B]
  {M : Lab finiteKit} {D : ALab finiteKit}
  {m : Msg ι B M} {J : Mark ι B D} {T : ℝ}

/-- Compression eval laws for a row. -/
structure EvalLaws (E : EvalSetup w H μ fiber (@reg) (@eval))
    (m : Msg ι B M) (J : Mark ι B D) (T : ℝ) (x : State H D.lab) : Prop where
  ok (ω) : OK w m J T (eval ω x)
  regular : reg (compress m J T x)
  eval_compress (ω) : eval ω (compress m J T x) = compress m J T (eval ω x)
  continuous_cost : Continuous (fun ω => cost m J T (eval ω x))
  integral_cost : ∫ ω, cost m J T (eval ω x) ∂μ = cost m J T x
  continuous_red : Continuous (fun ω => red m J T (eval ω x))
  integral_red_sq : ∫ ω, red m J T (eval ω x) ^ 2 ∂μ = red m J T x ^ 2

class EvalAPI : Prop where
  laws
    {Ω : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω]
    {w : ℝ} {H : Geo finiteKit} {μ : Measure Ω} [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    {fiber : Ω → Geo finiteKit}
    {reg : ∀ {A}, State H A → Prop}
    {eval : ∀ ω {A}, State H A → State (fiber ω) A}
    (E : EvalSetup w H μ fiber (@reg) (@eval))
    {ι B : Type} [Fintype ι] [AddCommGroup B] [Finite B]
    {M : Lab finiteKit} {D : ALab finiteKit}
    {m : Msg ι B M} {J : Mark ι B D} {T : ℝ} {x : State H D.lab} :
    OK w m J T x → reg x → EvalLaws E m J T x

lemma EvalSetup.laws [EvalAPI] [Finite B] (E : EvalSetup w H μ fiber (@reg) (@eval))
    {x : State H D.lab} (h : OK w m J T x) (hx : reg x) : EvalLaws E m J T x :=
  EvalAPI.laws E h hx

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
