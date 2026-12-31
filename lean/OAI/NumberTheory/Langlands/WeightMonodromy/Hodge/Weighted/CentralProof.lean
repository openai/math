module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.TranslatesFar
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Central
public import OAI.NumberTheory.Langlands.GeoAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Central.CentralAlgebra
import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Separation.CentralScale
import OAI.NumberTheory.Langlands.TranslatesCoefficient
import OAI.NumberTheory.Langlands.TranslatesScalar
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.ScalarSimple
import OAI.NumberTheory.Langlands.FRep.ScalarOp
import OAI.NumberTheory.Langlands.FRep.Continuous

/-!
# Separation applied to central forms
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open Central FRep

theorem centralProof [PeriodRings] [GeoAPI] [TranslatesFar] :
    CentralSeparation := by
  intro p _ L _ X hc hf bad τ h
  let j := L.val.toRingHom
  let f := τ ∘ action X
  have coeff : ∀ g, τ ((regular X).ρ g 1) = f g := fun g => by rw [regular_one]; rfl
  have fin : FiniteTranslates f :=
    FiniteTranslates.of_coeff (regular X) 1 τ coeff
  have iso := translateRep_iso (regular X) 1 τ coeff (cyclic X) (detects X h) fin
  have iso' := (iso.map j).trans (translateRep_map fin j)
  have funn : FrobeniusFunction (j ∘ f) := by
    refine ⟨?_,?_,fin.map j,?_⟩
    · have hy := (hc.copies X.dim).of_embeds (regular_embeds X)
      have hcont : Continuous f := by
        rw [← funext coeff]
        exact hy 1 τ
      exact (show Continuous j from continuous_subtype_val).comp hcont
    · intro x y
      refine congrArg j ?_
      dsimp only [f, Function.comp_apply]
      rw [map_mul, map_mul (action X), h.central]
    · refine iso'.finitelyRamified_iff.mp ((finitelyRamified_map_iff _).mpr ?_)
      have fam : (X.copies X.dim).FinitelyRamified :=
        finitelyRamified_pi_iff.mpr fun _ => hf
      exact fam.of_embeds (regular_embeds X)
  have notgeo : ¬ (translateRep funn.finite).Geometric := by
    intro h
    apply bad
    have g : (((regular X).map j).copies X.dim).Geometric :=
      geometric_pi_iff.mpr fun _ => iso'.geometric_iff.mpr h
    have g' := ((regular X).map_copies_iso j X.dim).geometric_iff.mpr g
    exact g'.of_subquotient ((subquotient_regular X).map j)
  have sep := (TranslatesFar.separation funn notgeo).onGood X hf
  exact ⟨sep, sep.onScales⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
