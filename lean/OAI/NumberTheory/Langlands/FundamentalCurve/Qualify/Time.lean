module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Shadow
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleHorizon
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ReturnGerm.GermBasic
import OAI.NumberTheory.Langlands.TapePrimes

/-!
# Displacement subgroup projects onto time
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac
variable {G : Type} [Group G] [TopologicalSpace G]
    [CompactSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

theorem closedScalar (H : Subgroup (TimeGroup G)) (hc : IsClosed (H : Set (TimeGroup G))) :
    IsClosedMap (fun z : H => TimeGroup.scalar (z : TimeGroup G)) := by
  have ce : IsClosedMap (fun x => ((x, ()) : TimeGroup Unit)) := by
    intro s hs
    convert hs.preimage (continuous_fst (Y := Unit)) using 1
    ext ⟨x,⟨⟩⟩
    simp
  exact ce.comp (isClosedMap_fst_of_compactSpace.comp hc.isClosedEmbedding_subtypeVal.isClosedMap)

theorem ontoTime (read : ReadsAll B) (H : Subgroup (TimeGroup G))
    (hc : IsClosed (H : Set (TimeGroup G))) (M : PrimeMotion B.P G)
    (disp : ∀ᶠ p in cofinite, ∀ e, M.alpha p e ∈ H) :
    Function.Surjective (fun z : H => TimeGroup.scalar (z : TimeGroup G)) := by
  intro x
  let σ (y : ℝ) : TimeGroup Unit := (Multiplicative.ofAdd y, ())
  let T := TimeGroup.scalar.toMonoidHom.domRestrict H
  have hd : ∀ᶠ p in cofinite, σ (logPrime p) ∈ T.range := by
    filter_upwards [disp] with p hp
    obtain ⟨e⟩ : Nonempty (B.P.Eval p) := by infer_instance
    exact ⟨⟨_, hp e⟩, rfl⟩
  obtain ⟨γ,hγ,_,hx⟩ := read.scalar.valid.toIsHorizon.exists_return
    ((Ultrafilter.of cofinite).map logPrime)
    (tendsto_logPrime.mono_left (Ultrafilter.of_le _)) x
  have hk : ∀ᶠ i in γ.filter, σ i.1 ∈ T.range := by
    change (∀ᶠ n in γ.base.toFilter, σ n ∈ T.range)
    rw [hγ]
    exact hd.filter_mono (Ultrafilter.of_le _)
  subst x
  change σ γ.time ∈ T.range
  refine (closedScalar H hc).isClosed_range.mem_of_tendsto
    (((show Continuous σ by fun_prop).tendsto _).comp γ.tendsto_time) ?_
  filter_upwards [hk, γ.tendsto_prime.eventually hd] with i h k
  exact T.range.div_mem k h

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
