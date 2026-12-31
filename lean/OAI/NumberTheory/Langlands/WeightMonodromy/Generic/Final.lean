module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.Monodromy
import OAI.NumberTheory.Langlands.WeightMonodromy.GenericClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Generic.OnComponent
import OAI.NumberTheory.Langlands.TraceDense
import OAI.NumberTheory.Langlands.PNT.ClosureDensity
import OAI.ArithmeticGeometry.Langlands.WeilHeightClosure

/-!
# Generic divisibility (gn:thm:polar)

Final.
-/

public section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open ArithmeticGeometry.Langlands

private theorem inputs : Inputs where
  toDeepAPI := deepAPI
  rich _ _ _ := by
    let := PNT.frobeniusDensity
    intro S ho hne
    refine ((PNT.FrobeniusDensity.frequently_primeDensity ho hne).filter_mono
      primeDensityPlaces_le_powerSavingPlaces).mono ?_
    rintro v ⟨g,h⟩
    exact ⟨g,h _ (AbsGal.degree_aFrob _)⟩
  height v x := by
    let := weilHeightFacts
    exact WeilHeightFacts.place_le_weilHeight v x

open _root_.Filter

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
  {p : ℕ} [Fact p.Prime]
variable {σ : E →+* QpBar p} {t : FinPlace F → E}

/-- Generic divisibility on a component. -/
theorem component {X : FRep (QpBar p) (AbsGal F)}
    {S : Set (monodromy X)} {c : monodromy X → Cp p}
    (cont : X.IsContinuous) (fin : X.FinitelyRamified)
    (reg : c ∈ regularSpace (QpBar p) (Cp p) (monodromy X))
    (central : ∀ x g, c (x*g*x⁻¹) = c g)
    (comp : Component (QpBar p) S)
    (seen : Seen σ (c ∘ mon X) (visits X S) t) :
    DepthResult (visits X S) t (∀ g ∈ S, c g = 0) := by
  let := inputs
  exact depth_component cont fin reg central comp seen

/-- Whole group assertion. -/
theorem wholeGroup {ι : Type} [Fintype ι] [Nonempty ι]
    {X : ι → FRep (QpBar p) (AbsGal F)} {w : ι → Cp p}
    (h : Whole X w) (seen : Seen σ (mix X w) Set.univ t) :
    ∃ j : ℤ, CommonDepth Set.univ t j ∧
      (∀ i, CommonDepth Set.univ t i → i = (j : WithTop ℤ)) := by
  let := inputs
  exact depth_whole h seen

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
