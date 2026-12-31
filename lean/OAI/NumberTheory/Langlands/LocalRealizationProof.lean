module

import OAI.NumberTheory.Langlands.GenericClosure

public import OAI.NumberTheory.Langlands.Realization.RealApprox

/-!
# Realization Kit

Realize by limit of models. The uniform kernel bound yields a distance bound,
so taking one sequence indeed realizes its limit. Paper 1 calculus:realize.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Realization

open CategoryTheory.Langlands Geometry.Langlands

open Filter LForm Finish
open scoped Ac Topology ENNReal

universe u
variable [GenericSeed.{u}] [Serre.Available.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
  [LengthComplete C] {P : FG C}
variable {B : LForm P}

set_option linter.unusedSectionVars false
local notation "U" => UFrame.omega
local notation "R" => UFrame.repeating U (evalLaw C)
local notation "E" => UFrame.localExact_repeatMap U (evalLaw C)

theorem scale : ((U).repeatMap (evalLaw C)).Scales 1 :=
  AF.scales_one_iff.mpr ⟨(U).repeatMap_exact _, fun X => by
    rw [UFrame.len_repeatMap,integral_evlen]⟩

def desk (P : FG C) : Desk (evalLaw C) ((E).fg scale P) (LForm P) where
  model x := x.model
  view := (E).form scale
  inf := (E).form_inf scale
  chart x := (E).chart scale x.chart
  move {x y} h := leMap x.chart y.chart h
  square {x y} h := by
    have e := (E).map_sq scale (((LForm.le_iff x y).mp h).gen_lift x.chart y.chart)
    rw [AF.map_aid,Mor.seq_aid] at e
    exact e
  trans {x y z} h k := leMap_trans h k x.chart y.chart z.chart
  ok l := by
    obtain ⟨m,h⟩ := (U).repeat_zoomOK (evalLaw C) (l 0).model
    exact ⟨m, h.mono fun i hi => hi.mono fun e he =>
      (evlen_win_one_iso e ((l i).chart.iso.trans (l 0).chart.iso.symm)).le.trans he⟩

theorem realizes_repeat : (E).Realizes scale := by
  intro P x
  apply (desk P).realizes
  refine Finish.ind x (isClosed_closure.preimage (by fun_prop)) ?_
  intro L
  rw [AF.LocalExact.cform_mk]
  exact subset_closure ⟨L,rfl⟩

open MeasureTheory

variable [LocalLimitsKit.{0,u}] [SemTensor C] [TailTensor C]


def repeatReal (C : Ac.{u}) [Abel C] [TauDepth C] [Measured C] [LocalCore C]
    [LengthComplete C] [SemTensor C] [TailTensor C] : Realization C where
  D := ((U).repeating (evalLaw C)).cat
  scalar h := by
    obtain ⟨e,_⟩ := (Eventually.of_forall (f := ae (evalLaw C)) (fun _ => True.intro)).exists
    suffices aux : ∀ (μ : Measure (Eval C)) [IsProbabilityMeasure μ],
        μ = Measure.dirac e → Subsingleton (Eval ((U).repeating μ).cat) by
      apply aux
      rw [← Measure.map_id (μ := evalLaw C),
        show id = (fun _ => e) from funext (fun _ => Subsingleton.elim _ _),
        Measure.map_const, measure_univ,one_smul]
    intro μ _ eq
    subst μ
    exact (U).evalLimit_subsingleton e
  F := (U).repeatST (evalLaw C)
  h := (U).localTensor_repeatST _
  k := scale
  realizes := realizes_repeat

end OAI.NumberTheory.Langlands.Realization

namespace OAI.NumberTheory.Langlands
universe u

instance [GenericSeed.{u}] [Serre.Available.{u}] [LocalLimitsKit.{0,u}] :
    RealizationKit.{u} where
  get C := Realization.repeatReal C

end OAI.NumberTheory.Langlands
