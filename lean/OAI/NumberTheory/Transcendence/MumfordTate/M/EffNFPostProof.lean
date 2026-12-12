module

public import OAI.NumberTheory.Transcendence.Eff.Galois
public import OAI.NumberTheory.Transcendence.MumfordTate.M.EffNFPost
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CodecCell
public import OAI.NumberTheory.Transcendence.MumfordTate.A.CellPostEff
public import OAI.NumberTheory.Transcendence.MumfordTate.EffAG.API

/-!
# Effective postcomposition
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Algorithm

open Effective Codec

attribute [local instance] Object.rep

lemma post_data [GQOrbit] [CellAPI] [ViewAPI] :
    Can (ALL (K : IntermediateField ℚ ℂ) [NumberField K], nfData K ⟶ₑ
      INPUT v : RingView (algebraMap ℚ K), ALL A : Object K,
      A.data ⟶ₑ (post v A).data) := by
  eff_intro K _ _ v A
  unfold Object.data
  eff_intro _
  eff_split
  · eff_split
    · eff_change getE A.label
      eff
    · eff_change cellData (v.postCell A.cell)
      eff
  · eff_change getE A.degree
    eff

theorem PostConversion.assemblyStep [GQOrbit] [CellAPI] [ViewAPI] [NFViewAPI] :
    PostConversion := by
  apply algorithm
  eff_intro x _
  eff_have : nfData x.K ∧ₑ x.obj.data
  · eff_apply decode (.field x.K ∧ₙ .object .coeff x.obj) <;> eff
  eff_obtain v _ := NFViewAPI.view x.K
  · eff
  rw [task_provide]
  eff_use v
  eff_apply encode ((post v x.obj).data ∧ₑ getE v.gen)
  · eff
  eff_split
  · eff_apply post_data <;> eff
  · eff

end OAI.NumberTheory.Transcendence.MumfordTate.M.Algorithm
