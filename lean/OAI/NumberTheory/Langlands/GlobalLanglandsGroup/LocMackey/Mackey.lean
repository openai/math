module

public import OAI.NumberTheory.Langlands.LocDefs
public import OAI.NumberTheory.Langlands.MotionArc.Arc
public import OAI.RepresentationTheory.Langlands.MackeyCondition.Mackey
public import OAI.NumberTheory.Langlands.PlacesRestrict
public import OAI.NumberTheory.Langlands.LocalWeil.LocalMap

/-! Mackey compatibility of localization. -/

@[expose] public noncomputable section

open NumberField

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open Langlands RepresentationTheory.Langlands

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F)

variable [HasLoc K]

/-- Double cosets match places, with square via *any* lifts of the local embeddings. -/
class LocMackey : Prop where
  fin {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    {ι : ClosureHom ℚ F} {ι' : ClosureHom ℚ E}
    (a : MotionArc K ι ι') (v : FinPlace F)
    {I : Type} (w : I → FinPlace E)
    (hw : Function.Injective w)
    (hs : ∀ w₀ : FinPlace E, w₀.restrict a.f.base = v ↔ w₀ ∈ Set.range w)
    (l : ∀ i, ClosureHom v.Comp (w i).Comp)
    (hc : ∀ i, Continuous (l i).base)
    (h : ∀ i x, (l i).base (algebraMap F v.Comp x) =
      algebraMap E (w i).Comp (a.f.base x)) :
      ∃ r : I → ZF K ι, MackeyCondition
        a.map.toMonoidHom (locFin K ι v).toMonoidHom
        (fun i ↦ (locFin K ι' (w i)).toMonoidHom)
        (fun i ↦ ((LocalWeil.map (l i) (hc i)).prodMap (.id SU2)).toMonoidHom)
        r
  inf {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    {ι : ClosureHom ℚ F} {ι' : ClosureHom ℚ E}
    (a : MotionArc K ι ι') (v : InfinitePlace F)
    {I : Type} (w : I → InfinitePlace E)
    (hw : Function.Injective w)
    (hs : ∀ w₀ : InfinitePlace E, w₀.comap a.f.base = v ↔ w₀ ∈ Set.range w)
    (l : ∀ i, ClosureHom v.Comp (w i).Comp)
    (hc : ∀ i, Continuous (l i).base)
    (h : ∀ i x, (l i).base (algebraMap F v.Comp x) =
      algebraMap E (w i).Comp (a.f.base x)) :
      ∃ r : I → ZF K ι, MackeyCondition
        a.map.toMonoidHom (locInf K ι v).toMonoidHom
        (fun i ↦ (locInf K ι' (w i)).toMonoidHom)
        (fun i ↦ (LocalWeil.map (l i) (hc i)).toMonoidHom)
        r

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
