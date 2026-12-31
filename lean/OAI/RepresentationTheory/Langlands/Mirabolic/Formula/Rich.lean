module

public import OAI.RepresentationTheory.Langlands.Mirabolic.Formula.Density
import OAI.NumberTheory.Langlands.UnipMeasure
import OAI.NumberTheory.Langlands.Unimodular
import OAI.NumberTheory.Langlands.SmRep.InductionDual

/-!
# Mirabolic formula from Frobenius
-/

noncomputable section

namespace OAI.RepresentationTheory.Langlands.Mirabolic

open NumberTheory.Langlands
open MGL BZ

variable {K : Type} [NontriviallyNormedField K] {n m a b c : ℕ} {ψ : AddCharacter K}

namespace Formula

open _root_.MeasureTheory

variable [LocalFld K] [IsUltrametricDist K]

omit [LocalFld K] [IsUltrametricDist K] in
private lemma closed : Topology.IsClosedEmbedding (unip n K).subtypeₜ :=
  isClosed_unip.isClosedEmbedding_subtypeVal

public lemma test (ψ : AddCharacter K) (g : MGL n K) : ∃ f : Test ψ n, eval g f = 1 :=
  (psiLine ψ n).evalCind_surjective closed.isInducing g _

variable [MeasurableSpace K] [BorelSpace K]

public lemma rich {dn : Measure (unip n K)} [dn.IsHaarMeasure]
    {dg ν : Measure (MGL n K)} [dg.IsHaarMeasure]
    (hq : IsQHaar (unip n K).subtype dn dg ν) : Rich ν := by
  refine ⟨fun ψ => test ψ 1, fun ψ W B h => ?_⟩
  have : SecondCountableTopology (unip n K) := closed.isInducing.secondCountableTopology
  let μ := SmRep.Mass.ofMeasure closed hq
  let π := psiLine ψ n
  let i := (unip n K).subtypeₜ
  obtain ⟨T,hT⟩ := (μ.cindEquiv closed π W).surjective (SmRep.Hom.ofPairing _ _ B h)
  let e : π := (1 : ℂ)
  let L : W →ₗ[ℂ] ℂ := (π.eval.flip e).comp T.toLinearMap
  have lin (w : W) (z : ℂ) : π.eval (T w) z = z * L w := by
    exact (congrArg (π.eval (T w)) (show z = z • e from (mul_one z).symm)).trans
      (map_smul _ z e)
  have hL : L ∈ wh ψ⁻¹ W := by
    intro u hu w
    rw [AddCharacter.inv_apply, Circle.coe_inv, eq_inv_mul_iff_mul_eq₀ (Circle.coe_ne_zero _),
      ← lin]
    have act : π.ρ ⟨u,hu⟩ e = (ψ (simpleSum u) : ℂ) := mul_one (ψ (simpleSum u) : ℂ)
    change π.eval (T ((W.pull i).ρ ⟨u,hu⟩ w)) _ = _
    rw [← act, T.comm, π.relDual_eval, SmRep.relMod_unimodular, SmRep.modulus_eq_one]
    exact one_mul _
  refine ⟨⟨L,hL⟩, fun f w => ?_⟩
  let D := SmRep.pairingDensity (T.toInd w) f
  have key : (fun g => eval g f * L (W.ρ g w)) = SmRep.densFn D := by
    funext g
    rw [← lin, SmRep.densFn, SmRep.modulus_eq_one]
    exact (one_mul _).symm
  change Pairs ν (fun g => eval g f * L (W.ρ g w)) _
  rw [key]
  refine ⟨SmRep.integrable_densFn hq D, ?_⟩
  have he := μ.eval_cindEquiv closed π W T f w
  rw [hT] at he
  exact he

end Formula
end OAI.RepresentationTheory.Langlands.Mirabolic
