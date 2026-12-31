module

public import OAI.NumberTheory.Langlands.LocalRecipe.Tail
public import OAI.NumberTheory.Langlands.ULPlan.TensorFun
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
import OAI.NumberTheory.Langlands.Length.Profile

/-!
# Repeating a local model, possibly at one evaluation

Application to scalar specialization (Paper 1, after calculus:localmodel).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.UFrame

open CategoryTheory.Langlands

open Filter MeasureTheory
open scoped Ac

universe u v

variable {I : Type u} (U : UFrame I)
variable {C : Ac.{v}} [Abel C] [TauDepth C] [Measured C] [LocalCore C]
variable (μ : Measure (Eval C)) [IsProbabilityMeasure μ]

@[instance_reducible]
def repeating : LocalRecipe U (fun _ => C) :=
  { LocalRecipe.standard U (fun _ => C) with law := fun _ => μ, prob := fun _ => inferInstance }

theorem repeat_moderate (X : C) : (U.repeating μ).Moderate (fun _ => X) := by
  obtain ⟨d,hd⟩ := LocalCore.torsion X
  refine ⟨⟨d,Eventually.of_forall fun _ => killed_iff_tau.mpr hd⟩, ?_⟩
  obtain ⟨b,h⟩ := bounded_evlen_h X
  exact ⟨b, Eventually.of_forall fun _ => Eventually.of_forall fun e =>
    ((evlen e).profile_zero_le_iff X b).mpr (h e)⟩

theorem repeat_zoomOK (B : FB C) : (U.repeating μ).ZoomOK (fun _ => B) := by
  obtain ⟨b,h⟩ := (isCompact_range (continuous_evlen (win 1 B))).bddAbove
  exact ⟨b, Eventually.of_forall fun _ => Eventually.of_forall fun e =>
    h ⟨e,rfl⟩⟩

variable [Serre.Available.{max u v}]

/-- Repetition, with a chosen evaluation law. -/
@[instance_reducible]
def repeatMap : AF C (U.repeating μ).cat :=
  (U.repeating μ).plan.into (fun _ => AF.id _) (U.repeat_moderate μ)

theorem repeatMap_map {X Y : C} (f : Mor X Y) :
    (U.repeatMap μ).map f = (U.repeating μ).plan.map _ _ (fun _ => f) := rfl

theorem repeatMap_exact : (U.repeatMap μ).Exact := by
  apply ULPlan.into_exact
  exact Eventually.of_forall fun _ _ _ _ _ _ h => h

theorem repeatMap_tau (X : C) (d : ℝ) :
    (U.repeatMap μ).map (tau d X) = tau d (U.repeatMap μ X) := rfl

theorem repeatMap_sub (X : C) (s : Sb X) :
    (U.repeatMap μ).sub s = (U.repeating μ).plan.sub _ (fun _ => s) := by
  unfold repeatMap
  rw [ULPlan.into_sub]
  apply ULPlan.sub_congr
  intro _
  exact AF.id_sub _

theorem len_repeatMap (X : C) :
    len _ (U.repeatMap μ X) = ∫ e, evlen e X ∂μ := by
  refine tendsto_nhds_unique ((U.repeating μ).transfers (U.repeatMap μ X)) ?_
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun i => ?_)
  change _ = ∫ e, evlen e X / 1 ∂μ
  simp

section

variable [SemTensor C] [TailTensor C]

@[instance_reducible]
def repeatST : STFun C (U.repeating μ).cat :=
  (U.repeating μ).plan.intoST (fun _ => STFun.id _) (U.repeat_moderate μ)

theorem repeatST_toAF : (U.repeatST μ).toAF = U.repeatMap μ := rfl

theorem repeatST_mul (X Y : C) : (U.repeatST μ).mul X Y = IsoA.refl _ := rfl

variable [LocalLimitsKit.{u,v}]

theorem repeatMap_unit (d : ℝ) :
    U.repeatMap μ (win d (winUnit C)) = win d (winUnit (U.repeating μ).cat) := rfl

theorem repeatMap_down {a b} (h : a ≤ b) :
    (U.repeatMap μ).map (down (winUnit C) h) = down (winUnit (U.repeating μ).cat) h := rfl

theorem repeatMap_winTail (d : ℝ) (X : C) :
    (U.repeatMap μ).map (winTail d X) = winTail d (U.repeatMap μ X) := rfl

end

variable (e : Eval C)

/-- Repetition at a single evaluation. -/
abbrev evalLimit : Ac := (U.repeating (Measure.dirac e)).cat

/-- Specialization to a scalar local limit. -/
abbrev specialize : AF C (U.evalLimit e) := U.repeatMap (Measure.dirac e)

@[simp] theorem len_specialize (X : C) :
    len _ (U.specialize e X) = evlen e X := by
  rw [specialize, len_repeatMap, integral_dirac]

theorem evalLimit_subsingleton [LocalLimitsKit.{u,v}] :
    Subsingleton (Eval (U.evalLimit e)) :=
  (LocalRecipe.standard U (fun _ => C)).subsingleton_atPoint (fun _ => e)

end OAI.NumberTheory.Langlands.UFrame
