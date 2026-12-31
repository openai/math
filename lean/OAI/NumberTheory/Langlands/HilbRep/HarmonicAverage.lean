module

public import OAI.NumberTheory.Langlands.HilbRepCore
public import OAI.NumberTheory.Langlands.HilbRepIntegral
public import OAI.NumberTheory.Langlands.TimeGroup.Measure
public import OAI.NumberTheory.Langlands.TimeGroup.Incl

/-!
# Averages of the time-group action

Convention of P2 §48: integrate the right action, so invert in the representation.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

open _root_.MeasureTheory TimeGroup

variable {K : Type*} [Group K] [TopologicalSpace K] (V : HilbRep (TimeGroup K))

/-- Restriction to an open subgroup in the compact direction. -/
abbrev resTime (H : OpenSubgroup K) : HilbRep (TimeGroup H) :=
  V.comp (incl H).toMonoidHom (incl H).continuous

variable [IsTopologicalGroup K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {f : TimeGroup K → ℂ}

/-- Average of the right action. -/
def timeAverage (f : TimeGroup K → ℂ) : V →L[ℂ] V :=
  pointInt (kappa K) (fun z => f z • V.ρ z⁻¹)

/-- Average on a subgroup. -/
def subAverage (H : OpenSubgroup K) (g : TimeGroup H → ℂ) : V →L[ℂ] V :=
  (V.resTime H).timeAverage g

lemma timeAverage_apply_of_integrable
    (h : ∀ v, Integrable (fun z => f z • V.ρ z⁻¹ v) (kappa K)) (v : V) :
    V.timeAverage f v = ∫ z, f z • V.ρ z⁻¹ v ∂kappa K :=
  pointInt_apply (T := fun z => f z • V.ρ z⁻¹) h v

lemma integrable_timeAverage (hf : Continuous f) (hc : HasCompactSupport f) (v : V) :
    Integrable (fun z => f z • V.ρ z⁻¹ v) (kappa K) :=
  (hf.smul ((V.continuous_ρ v).comp continuous_inv)).integrable_of_hasCompactSupport
    hc.smul_right

lemma timeAverage_apply (hf : Continuous f) (hc : HasCompactSupport f) (v : V) :
    V.timeAverage f v = ∫ z, f z • V.ρ z⁻¹ v ∂kappa K :=
  V.timeAverage_apply_of_integrable (V.integrable_timeAverage hf hc) v

lemma subAverage_apply (H : OpenSubgroup K) {g : TimeGroup H → ℂ}
    (hg : Continuous g) (hc : HasCompactSupport g) (v : V) :
    V.subAverage H g v = ∫ z, g z • V.ρ (incl H (z⁻¹)) v ∂kappa H :=
  (V.resTime H).timeAverage_apply hg hc v

end OAI.NumberTheory.Langlands.HilbRep
