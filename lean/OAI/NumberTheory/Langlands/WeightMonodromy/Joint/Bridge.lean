module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.Estimate
public import OAI.NumberTheory.Langlands.WeightMonodromy.Joint.LogLaw.LogEuler
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.WeightsBasic

/-!
# Trace estimates from Harmonica
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Joint


open Filter PNT Frequency

variable [PeriodRings]
  {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X : FRep (QpBar p) (AbsGal F)} {ι : QpBar p ≃+* ℂ} {w : ℤ}

variable [BlockPurity]

theorem pure_of_weight (hs : X.Simple) (hg : X.Geometric) (hw : X.HasWeight ι (-w)) :
    X.arithWeight = w ∧ ∀ v, X.Good v → FrobInfo ι X w v := by
  obtain ⟨e, purity⟩ := BlockPurity.simple ι hg hs
  have h := hasWeight_of_info (hg.eventually_good.mono purity)
  have he := neg_inj.mp (hw.unique h hs.dim_pos)
  subst w
  exact ⟨e, purity⟩

class FrequencyAssumption [PeriodRings] : Prop where
  conclusion : NumberFieldConclusion

variable [GeoAPI] [FrequencyAssumption]

theorem trace_estimates (hs : X.Simple) (hg : X.Geometric) (hw : X.HasWeight ι (-w)) :
    let f (v : FinPlace F) := ((v.q : ℝ) ^ (-(w : ℝ) / 2)) • ι (X.aFrobTrace v)
    Law (ideals F) f (X.tateMult w) ∧
    LogLaw (fun v => (f v).re) (X.tateMult w) := by
  classical
  intro f
  have h : Set.Finite {v | ¬X.Good v} := hg.eventually_good
  let S := h.toFinset
  have hX : ForPartial X w S :=
    { geom := hg
      semisimple := hs.semisimple
      weights := fun _ hs hsub =>
        (pure_of_weight hs (hg.of_subquotient hsub) (hw.of_isSubquotient hsub)).1
      good := fun _ hv => by simpa [S] using hv }
  obtain ⟨-, law, plane⟩ := FrequencyAssumption.conclusion X ι w S hX
  have he : partialTrace X ι w S =ᶠ[cofinite] f :=
    hg.eventually_good.mono (fun v hv => ite_eq_right (by simpa [S] using hv))
  have hlog := LogLaw.of_halfPlane
    (fun v hv => ((pure_of_weight hs hg hw).2 v (hX.good v hv)).norm) plane
  exact ⟨law.congr he, hlog.congr (he.mono fun _ hv => congrArg Complex.re hv)⟩

theorem polyInput : GradedInput .poly where
  geo _ _ hs hg hw := (trace_estimates hs hg hw).1

end OAI.NumberTheory.Langlands.WeightMonodromy.Joint
