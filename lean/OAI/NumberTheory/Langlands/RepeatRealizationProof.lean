module

public import OAI.CategoryTheory.Langlands.RepeatRealizationKit.RepeatRealization
import OAI.NumberTheory.Langlands.Realization.RealApprox
import OAI.NumberTheory.Langlands.BLWindow
import OAI.NumberTheory.Langlands.LocalExactBL

/-! # Single-repeat realization on BL -/

noncomputable section

namespace OAI.NumberTheory.Langlands.Realization
open MeasureTheory BF
open scoped Ac

universe u

section
variable {C : Ac} [Abel C] [Tau C] {A : FB C} {x y z : BL A}

theorem exists_slide (h : x ≤ y) :
    ∃ f : Mor x.model y.model, (bd C).map f ≫ₐ y.chart.hom = x.chart.hom := by
  have l : Sends x.chart.hom (BL.base _) y := (act_le _).mp ((BL.chart_act _).trans_le h)
  have r : Sends y.chart.inv y (BL.base _) := (le_act _).mp (BL.chart_act _).ge
  obtain ⟨f,e⟩ := sends_base_iff.mp (l.seq r)
  exact ⟨f,by rw [e,Mor.seq_assoc,y.chart.inv_hom,Mor.seq_aid]⟩

def slide (h : x ≤ y) := (exists_slide h).choose

theorem square (h : x ≤ y) : (bd C).map (slide h) ≫ₐ y.chart.hom = x.chart.hom :=
  (exists_slide h).choose_spec

theorem slide_trans (h : x ≤ y) (k : y ≤ z) : slide h ≫ₐ slide k = slide (h.trans k) := by
  apply bd_faithful
  apply z.chart.hom_isIso.cancel_right.mp
  rw [AF.map_seq,Mor.seq_assoc,square,square,square]

end

variable [GenericSeed.{u}] [Serre.Available.{u}] {C : Ac.{u}} [Abel C] [TauDepth C]
  [Measured C] [LocalCore C]
variable {ι : Type} (U : UFrame ι) [U.CI] (μ : Measure (Eval C)) [IsProbabilityMeasure μ]

local notation "E" => U.localExact_repeatMap μ

def blDesk (A : FB C) :
    Desk μ (gen _ ((E).fb A)) (BL A) where
  model x := x.model
  view x := ((E).bl x).toForm
  inf x y := by rw [AF.LocalExact.bl_inf,BL.toForm_inf]
  chart x := {
    iso := bisoGen ((E).biso x.chart)
    ok := by
      rw [AF.LocalExact.bl,BL.toForm_act,BL.toForm_base,LForm.reframe_base]
  }
  move := slide
  square {x y} h := by
    change _ ≫ₐ bmapGen ((E).bmap y.chart.hom) = bmapGen ((E).bmap x.chart.hom)
    rw [← bmapGen_bd, ← bmapGen_seq, ← AF.LocalExact.bmap_bd,
      ← AF.LocalExact.bmap_seq,square]
  trans := slide_trans
  ok l := by
    obtain ⟨m,h⟩ := U.repeat_zoomOK μ A
    exact ⟨m,h.mono fun i hi => hi.mono fun e he =>
      ((evlen e).win_iso (l i).chart 1).le.trans he⟩

public theorem repeat_bl : (E).RealizesBL :=
  fun {A} => (blDesk U μ A).realizes

end OAI.NumberTheory.Langlands.Realization

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

public theorem repeatRealizationKit : RepeatRealizationKit where
  real_at U := fun _ => Realization.repeat_bl U _

end OAI.NumberTheory.Langlands
