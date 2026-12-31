module

public import OAI.NumberTheory.Langlands.FieldContact
public import OAI.NumberTheory.Langlands.ContactSetup
import OAI.NumberTheory.Langlands.AbsDegree

/-!
# Contact in the field stabilizer, and restriction to the rational field
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

open TimeGroup _root_.MeasureTheory

namespace Prolong

open FundamentalCurve

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

section
variable {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
  {v : Place F} (P : Prolong K ι v)

lemma stabilizer_period : HasPeriod P.D v.period :=
  v.hasPeriod _ P.times

/-- Absolute embedding. -/
def inclAbs : P.D →ₜ* P.pt.D where
  toFun z := ⟨ZF.subtype K ι z, z.2⟩
  continuous_toFun := ((map_continuous (ZF.subtype K ι)).comp continuous_subtype_val).subtype_mk _
  map_one' := Subtype.ext (map_one (ZF.subtype K ι))
  map_mul' _ _ := Subtype.ext (map_mul (ZF.subtype K ι) _ _)

lemma inclAbs_injective : Function.Injective P.inclAbs := fun _ _ h =>
  Subtype.ext ((ZF.subtype_isOpenEmbedding K ι).injective (congrArg Subtype.val h))

variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

/-- The measure on the field stabilizer. -/
def massD : Measure P.D := onSubgroup P.D P.fieldContact

lemma finite_massD : FiniteOffOne P.massD := P.good_fieldContact.finite_onSubgroup

lemma preserving_massD :
    MeasurePreserving Subtype.val P.massD P.fieldContact := P.good_fieldContact.preserving_subtype

@[instance_reducible] def fieldSetup : LocalLaw.Setup P.D :=
  P.good_fieldContact.setup P.stabilizer_period

end


variable {ι : ClosureHom ℚ ℚ} {v : Place ℚ} (P : Prolong K ι v)

lemma inclAbs_surjective : Function.Surjective P.inclAbs :=
  fun z => ⟨⟨(ZF.rational K ι).symm z,z.2⟩,rfl⟩

variable [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]

lemma map_fieldContact_rat :
    P.fieldContact.map (ZF.subtype K ι) = P.pt.contact := by
  have e : absDegree v.Comp = 1 := by
    apply absDegree_eq_one_of_dense
    rw [show (Rat.cast : ℚ → v.Comp) = algebraMap ℚ v.Comp by ext; simp]
    exact v.denseRange
  have hm := (ZF.subtype_isOpenEmbedding K ι).measurableEmbedding
  rw [P.fieldContact_eq, e, one_smul, hm.map_comap,
    (ZF.subtype_surjective _ _).range_eq, Measure.restrict_univ]

lemma map_massD_rat :
    P.massD.map P.inclAbs = P.pt.setup.lam := by
  have hm : MeasurableEmbedding (Subtype.val : P.pt.D → _) :=
    MeasurableEmbedding.subtype_coe P.pt.D.isClosed'.measurableSet
  apply hm.map_injective
  rw [P.pt.preserving_lam.map_eq, Measure.map_map hm.measurable
    (map_continuous P.inclAbs).measurable]
  change P.massD.map (ZF.subtype K ι ∘ Subtype.val) = _
  rw [← Measure.map_map (map_continuous _).measurable P.preserving_massD.measurable,
    P.preserving_massD.map_eq,P.map_fieldContact_rat]

omit [HasContact K] in
lemma preserving_beta_rat :
    MeasurePreserving P.inclAbs (beta P.D) (beta P.pt.D) :=
  beta_preserving _ P.inclAbs_surjective (fun _ => rfl) P.stabilizer_period

end OAI.NumberTheory.Langlands.Prolong
