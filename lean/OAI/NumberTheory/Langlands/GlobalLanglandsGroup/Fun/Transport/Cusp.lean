module

public import OAI.NumberTheory.Langlands.AutDefs
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Transport.Adeles
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Transport.Haar
import OAI.NumberTheory.Langlands.HaarDiscrete
import OAI.NumberTheory.Langlands.MGL.QuotBasic
import OAI.NumberTheory.Langlands.AdelicRational

/-! Cuspidality condition transports under field isomorphisms. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Transport

open _root_.NumberField

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]


open MGL _root_.MeasureTheory Topology

variable {n : ℕ} {ι : Type} [LinearOrder ι] [Fintype ι] (s : Blocks n ι)
  (e : F ≃+* E)

private def adU : s.unipotent (Adele F) ≃ₜ* s.unipotent (Adele E) where
  toFun := s.unipotentMap (ad e).toRingHom
  invFun := s.unipotentMap (ad e).symm.toRingHom
  left_inv x := Subtype.ext ((ad e).mgl.symm_apply_apply x.val)
  right_inv x := Subtype.ext ((ad e).mgl.apply_symm_apply x.val)
  map_mul' := map_mul _
  continuous_toFun := ((ad e).mgl.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((ad e).mgl.symm.continuous.comp continuous_subtype_val).subtype_mk _

private def ratU [TopologicalSpace (MGL n F)] [DiscreteTopology (MGL n F)]
    [TopologicalSpace (MGL n E)] [DiscreteTopology (MGL n E)] :
    s.unipotent F ≃ₜ* s.unipotent E where
  toFun := s.unipotentMap (e : F →+* E)
  invFun := s.unipotentMap (e.symm : E →+* F)
  left_inv x := Subtype.ext ((ratMap e).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((ratMap e).apply_symm_apply x.val)
  map_mul' := map_mul _
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

private lemma disc (F : Type) [Field F] [NumberField F] : DiscreteEmbedding (s.unipotentRat F) := by
  apply DiscreteEmbedding.of_comp (j := (s.unipotent (Adele F)).subtype) _ continuous_subtype_val
  exact (discreteEmbedding_rat n F).comp (s.unipotent F).subtype_injective

private local instance sct (F : Type) [Field F] [NumberField F] :
    SecondCountableTopology (s.unipotent (Adele F)) :=
  IsInducing.subtypeVal.secondCountableTopology

private lemma haar (F : Type) [Field F] [NumberField F] :
    IsDQHaar (s.unipotentRat F) (s.unipotentHaar (Adele.haar F)) (s.unipotentDHaar F) :=
  isDQHaar_dQHaar (disc s F) _

theorem cusp {f : MGL n (Adele E) → ℂ} (cf : Continuous f)
    (rf : ∀ γ g, f (MGL.rat γ * g) = f g)
    (hf : IsCuspidal f) :
    IsCuspidal (f ∘ (ad e).mgl) := by
  apply withRatDiscrete n F
  intro _ _ _ _ _
  apply withRatDiscrete n E
  intro _ _ _ _ _ a b h ha hb g
  let s := Blocks.bin a b h
  have comm (x) : adU s e (s.unipotentRat F x) = s.unipotentRat E (ratU s e x) :=
    Subtype.ext (rat e x.val)
  obtain ⟨_,_,t⟩ := transport (haar s E).isQHaar (haar s F).isQHaar
    (disc s E).isClosedEmbedding _ _ comm
  simp only [Function.comp_apply,map_mul]
  let y := (ad e).mgl g
  specialize t (fun x ↦ f (x.val * y)) (cf.comp (continuous_subtype_val.mul_const _))
    (fun z x ↦ by rw [Subgroup.coe_mul,mul_assoc]; exact rf z.val _)
  exact t.trans (by rw [hf a b h ha hb y,mul_zero])

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Transport
