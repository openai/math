module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.Integration

/-!
# Logarithmic one-form representatives: an analytic criterion

API for passing de Rham inputs to more concretely analytic arguments,
in particular for curves (Jac branch). A relative Betti class in F¹ on
a smooth pair has a representative by a closed form logarithmic at
infinity; this file provides the vocabulary for that output.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Betti Filter Topology

variable {X D Y : Type} [TopologicalSpace X] [Plots X]
  [TopologicalSpace D] [Plots D] [TopologicalSpace Y] [Plots Y]

namespace Form

/--
In a neighborhood of each point `y` at infinity (or in the interior),
a finite sum of `a db/b`, with coefficients holomorphic there and
the `b`'s not vanishing in the interior.
-/
def AnalyticLog (α : Form X) (j : X → Y) : Prop :=
  ∀ y : Y, ∃ (ι : Type) (_ : Fintype ι) (a b : ι → Y → ℂ),
    (∀ i, HolAt (a i) y) ∧ (∀ i, HolAt (b i) y) ∧
    ∀ᶠ z in 𝓝 y, ∀ x, j x = z →
      (∀ i, b i z ≠ 0) ∧
      ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        [Plots E] [IsSmoothModel E] (p : E → X) (t : E), p t = x → SmoothAt p t →
        α.eval p t = ∑ i, (a i z / b i z) • Ext.ι (fderiv ℝ (b i ∘ j ∘ p) t)

variable {α β : Form X} {j : X → Y}

lemma AnalyticLog.zero : AnalyticLog (0 : Form X) j := by
  intro y
  exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun i => i.elim, fun i => i.elim,
    .of_forall fun _ _ _ => ⟨fun i => i.elim, fun p t _ _ => by simp⟩⟩

lemma AnalyticLog.add (h : α.AnalyticLog j) (g : β.AnalyticLog j) :
    (α + β).AnalyticLog j := by
  intro y
  obtain ⟨ι, _, a,b,ha,hb,hx⟩ := h y
  obtain ⟨κ, _, c,d,hc,hd,hy⟩ := g y
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim a c, Sum.elim b d,
    Sum.rec ha hc, Sum.rec hb hd, ?_⟩
  filter_upwards [hx,hy] with z hz hz' x he
  refine ⟨Sum.rec (hz x he).1 (hz' x he).1, ?_⟩
  intro E _ _ _ _ _ p t e hp
  rw [eval_add, (hz x he).2 p t e hp, (hz' x he).2 p t e hp, Fintype.sum_sum_type]
  rfl

lemma AnalyticLog.smul (h : α.AnalyticLog j) (c : ℂ) : (c • α).AnalyticLog j := by
  intro y
  obtain ⟨ι, _, a,b,ha,hb,hx⟩ := h y
  refine ⟨ι, inferInstance, fun i x => c * a i x, b,
    fun i => regAt_const.mul (ha i), hb, ?_⟩
  filter_upwards [hx] with z hz x he
  refine ⟨(hz x he).1, ?_⟩
  intro E _ _ _ _ _ p t e hp
  simp_rw [eval_smul, (hz x he).2 p t e hp,
    mul_div_assoc, mul_smul, Finset.smul_sum]

end Form

open Form

/-- Relative Betti class represented by a logarithmic form, d-closed
and restricting to zero. -/
def logPeriods (j : X → Y) (f : C(D,X)) (hf : ∀ x, SmoothAt f x) :
    Submodule ℂ (relCohom ℂ f 1) where
  carrier := {z | ∃ α : Form X, α.HasDeg 1 ∧ d α = 0 ∧ pullGlobal f hf α = 0 ∧
    α.AnalyticLog j ∧ (relRestrictSmooth ℂ f hf).H 1 z = relIntegralClass f hf 1 α 0}
  zero_mem' := ⟨0, hasDeg_zero _, map_zero _, map_zero _, .zero, by simp⟩
  add_mem' := by
    rintro z z' ⟨α,a,h,g,l,e⟩ ⟨β,b,h',g',l',e'⟩
    refine ⟨α + β, a.add b, by rw [map_add,h,h',add_zero],
      by rw [map_add,g,g',add_zero], l.add l', ?_⟩
    rw [map_add,e,e',← relIntegralClass_add _ h (by rw [map_zero,g]) h' (by rw [map_zero,g']),
      add_zero]
  smul_mem' := by
    rintro c z ⟨α,a,h,g,l,e⟩
    refine ⟨c • α, a.smul c, by rw [map_smul,h,smul_zero],
      by rw [map_smul,g,smul_zero], l.smul c, ?_⟩
    rw [(relRestrictSmooth_linear f hf ℂ).H_smul,e,
      ← relIntegralClass_smul _ h (by rw [map_zero,g]), smul_zero]

end OAI.NumberTheory.Transcendence.Analytic
