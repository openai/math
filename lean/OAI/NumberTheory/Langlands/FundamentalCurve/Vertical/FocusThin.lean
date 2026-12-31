module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveTapeAPI
public import OAI.NumberTheory.Langlands.Profile.Translate

/-!
# Centered focusing is thin
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {J : Type} [Finite J] {y : J}

open Filter
open scoped Topology

omit [B.R.NeutralTensor] in
theorem eventually_focus {v : T.Z}
    {P : Profile T.K → Prop}
    (h : ∀ᶠ f in Profile.thin T.K, P (f.right v))
    (A : T.Atlas) (w : ℝ) :
    ∀ᶠ f in A.label.source.focusing w v, P f := by
  obtain ⟨U,hU,c,hc,h⟩ := Profile.eventually_thin.mp h
  have ht : Tendsto (· * v⁻¹) (𝓝 v) (𝓝 1) := by
    have hc : Continuous (· * v⁻¹) := by fun_prop
    simpa using hc.tendsto v
  filter_upwards [A.label.source.eventually_focus w (ht hU) hc] with f hf
  have hf' : f.Thin U c v := ⟨hf.support,hf.le⟩
  have hf'' := (Profile.thin_right v⁻¹).mpr hf'
  rw [mul_inv_cancel] at hf''
  simpa using h _ hf''

end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
