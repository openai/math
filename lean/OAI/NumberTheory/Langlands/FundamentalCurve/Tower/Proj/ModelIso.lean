module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProjBasic
public import OAI.NumberTheory.Langlands.LevelAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.IsTape

/-! Canonical model of straight level at index `LieQuotient.ofHom f`. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Proj

open ArithmeticIntersections TimeGroup LieQuotient Function

variable {B : Base} {T : Tower B}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
      [BorelSpace G] [IsCompactLie G]
    {m : PrimeMotion B.P G} {f : T.K →ₜ* G}
    (hf : T.Proj m (map f)) (hm : m.IsLevel)
include hf hm

/-- Coordinate change identifying `G` with its Lie stage. -/
def modelIso : G ≃ₜ* (ofHom f).G :=
  have hs : Surjective (ofHomIncl f) := by
    intro g
    obtain ⟨x,hx⟩ := hf.surjective hm (1,g)
    exact ⟨_, (ofHomIncl_proj f x.2).trans (congrArg Prod.snd hx)⟩
  have hc := map_continuous (ofHomIncl f)
  have hq := hc.isClosedMap.isQuotientMap hc hs
  ((MulEquiv.ofBijective (ofHomIncl f) ⟨ofHomIncl_injective f,hs⟩).toContinuousMulEquiv
    fun _ => hq.isCoinducing.isOpen_preimage).symm

theorem modelIso_apply (k : T.K) : hf.modelIso hm (f k) = (ofHom f).proj k := by
  apply (hf.modelIso hm).symm.injective
  rw [ContinuousMulEquiv.symm_apply_apply]
  exact (ofHomIncl_proj f k).symm

theorem modelIso_comp :
    (map (hf.modelIso hm)).comp (map f) = map (ofHom f).proj := by
  ext z
  · rfl
  · exact hf.modelIso_apply hm _

variable [T.Valid]

theorem model_transition :
    m.Transition (T.motion (ofHom f)) (map (hf.modelIso hm)) :=
  (hf.transition_iff (T.proj_motion _) hm _).mpr (hf.modelIso_comp hm)

/-- Equality of acted cut systems under identification. -/
theorem D_model [B.Valid] [B.R.NeutralTensor] [TransitionAPI] :
    m.D = (T.motion (ofHom f)).D.comp
      (map (hf.modelIso hm)).toMonoidHom :=
  ((hf.model_transition hm).quotient hm (T.isLevel _)).eq_comp_of_injective
    fun _ _ e => by
      have a := congrArg Prod.fst e
      have b := congrArg Prod.snd e
      exact Prod.ext a ((hf.modelIso hm).injective b)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Proj
