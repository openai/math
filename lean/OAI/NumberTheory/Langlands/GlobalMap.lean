module

public import OAI.NumberTheory.Langlands.SelmerGlobal
public import OAI.NumberTheory.Langlands.ConditionMap
public import OAI.NumberTheory.Langlands.FRep.Functor

/-!
# Functoriality and monotonicity of Selmer groups
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands

lemma BK.gOn_mono {F : Type} [Field F] [NumberField F] :
    Monotone (BK.gOn (F := F)) := by
  intro S T h v
  by_cases hv : v ∈ S
  · rw [BK.gOn_mem hv, BK.gOn_mem (h hv)]
  · rw [BK.gOn_notMem hv]
    unfold BK.gOn
    split
    · exact (by decide : BK.f ≤ BK.g)
    · exact le_rfl

namespace FRep

variable [PeriodRings] (p : ℕ) [Fact p.Prime]
    {E : Type} [Field E] [TopologicalSpace E] [IsTopologicalRing E] [Algebra ℚ_[p] E]

section

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

lemma localCondition_functorial (b : BK) :
    H1Functorial (fun X : FRep E (AbsGal K) => X.localCondition p b) := by
  intro X Y f z
  unfold localCondition
  split
  · exact f.pushH1_mem_pCondition
  · exact f.pushH1_mem_awayCondition

lemma localCondition_mono [BK.Mono] (X : FRep E (AbsGal K)) :
    Monotone (X.localCondition p) := by
  unfold localCondition
  split
  · exact X.pCondition_mono _
  · exact X.awayCondition_mono _

lemma localCondition_e_le_f (X : FRep E (AbsGal K)) :
    X.localCondition p .e ≤ X.localCondition p .f := by
  unfold localCondition
  split
  · exact X.pCondition_e_le_f _
  · exact bot_le

end

variable {F : Type} [Field F] [NumberField F]

lemma selmerBy_functorial (b) :
    H1Functorial (fun X : FRep E (AbsGal F) => X.selmerBy p b) := by
  intro X Y f z
  rw [mem_selmerBy, mem_selmerBy]
  intro h v
  let g : (X.loc v).Hom (Y.loc v) := ⟨f.toLinearMap, fun _ => f.2 _⟩
  have e : Y.locH1 v (f.pushH1 z) = g.pushH1 (X.locH1 v z) := by
    induction z using H1.inductionOn; rfl
  rw [e]
  exact localCondition_functorial p _ g (h v)

lemma selmerOver_functorial (T) :
    H1Functorial (fun X : FRep E (AbsGal F) => X.selmerOver p T) :=
  selmerBy_functorial p _

lemma selmerBy_mono [BK.Mono] (X : FRep E (AbsGal F)) :
    Monotone (X.selmerBy p) :=
  fun _ _ h => X.selmerWith_mono (fun v => (X.loc v).localCondition_mono p (h v))

lemma selmerOver_mono [BK.Mono] (X : FRep E (AbsGal F)) :
    Monotone (X.selmerOver p) :=
  (X.selmerBy_mono p).comp BK.gOn_mono

variable {p}

lemma selmer_functorial (T) :
    H1Functorial (fun X : FRep (QpBar p) (AbsGal F) => X.selmer T) :=
  selmerOver_functorial p _

lemma geomExt_functorial :
    H1Functorial (fun X : FRep (QpBar p) (AbsGal F) => X.geomExt) :=
  h1Functorial_iSup selmer_functorial

variable [BK.Mono] (X : FRep (QpBar p) (AbsGal F))

lemma selmer_mono : Monotone X.selmer := X.selmerOver_mono p

lemma mem_geomExt (z) : z ∈ X.geomExt ↔ ∃ T, z ∈ X.selmer T :=
  Submodule.mem_iSup_of_directed X.selmer X.selmer_mono.directed_le

end FRep
end OAI.NumberTheory.Langlands
