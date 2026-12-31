module

public import OAI.NumberTheory.Langlands.FRep.GeoGlobal
public import OAI.NumberTheory.Langlands.Cp.SenBasic

/-!
# The whole-group weighted character
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Generic

open Filter

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
variable {p : ℕ} [Fact p.Prime]

variable {ι : Type} [Fintype ι]
  (X : ι → FRep (QpBar p) (AbsGal F)) (w : ι → Cp p)

structure Whole : Prop where
  continuous (i) : (X i).IsContinuous
  finite (i) : (X i).FinitelyRamified
  simple (H : OpenSubgroup (AbsGal F)) (i) :
    ((X i).comp H.toSubgroup.subtype).Simple
  distinct (H : OpenSubgroup (AbsGal F)) :
    Pairwise fun i j =>
      ¬ ((X i).comp H.toSubgroup.subtype).Iso ((X j).comp H.toSubgroup.subtype)
  nonzero (i) : w i ≠ 0

def mix (g : AbsGal F) :=
  ∑ i, w i * algebraMap (QpBar p) (Cp p) ((X i).char g)

end OAI.NumberTheory.Langlands.WeightMonodromy.Generic
