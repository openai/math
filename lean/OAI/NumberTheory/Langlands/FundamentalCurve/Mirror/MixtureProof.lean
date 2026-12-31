module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mixture
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Gram
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Meter.MeterLaw
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Reciprocal
import OAI.NumberTheory.Langlands.Sb.SbPairTensor
import OAI.NumberTheory.Langlands.TensorSbBasic

/-! Proof of the product interface from sampling. -/



noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open Matrix
open scoped Ac Space


namespace Tape

variable {C : Ac} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
variable {X Y : C} {ι : Type*} {S : Tape ι X} {T : Tape ι Y} {U : Tape ι (X ⊗ₒ Y)}

lemma multiplies.image (h : S.multiplies T U) (i) :
    (Sb.pair X Y).rect (S.image i) (T.image i) ≤ U.image i := by
  rw [Sb.rect_eq_tensor, Tape.image, Tape.image, ← Mor.range_tensor]
  exact has.range_le h i

lemma multiplies.tests [LengthComplete C] (h : S.multiplies T U)
    {A B K} (hk : ∀ i, (Sb.pair X Y).rect (A i) (B i) ≤ K i) :
    (S.tests id A).multiplies (T.tests id B) (U.tests id K) := by
  rw [multiplies, has_tests]
  refine ⟨h.has (le_iff.mp (tests_le ..)) (le_iff.mp (tests_le ..)), ?_⟩
  intro i
  suffices ((S.tests id A).val i ⊗ₐ (T.tests id B).val i).range ≤ K i from
    fun y => this ⟨_,rfl⟩
  rw [Mor.range_tensor, ← Sb.rect_eq_tensor]
  refine le_trans ((Sb.pair X Y).rect_mono ?_ ?_) (hk i)
  · rintro _ ⟨x,rfl⟩
    exact mem_of_tests (read_mem ..) i
  · rintro _ ⟨x,rfl⟩
    exact mem_of_tests (read_mem ..) i

end Tape


namespace Mosaic

variable [Phases] [Division] [TorsionData] [UnaryLaws]
variable {L : Type} [AddCommGroup L]
variable {C : Ac.{0}} [Space C] [Abel C] [Measured C] [Tensor C] {X Y : C}

variable [LengthComplete C] [TensorMeasured C]
variable {a : Mosaic L X} {b : Mosaic L Y} {c : Mosaic L (X ⊗ₒ Y)}

lemma Mixes.fires (h : a.Mixes b c) (x n) :
    Meter.Fires (a.probes x n) (b.probes x n) (c.probes x n) (Sb.pair X Y) := by
  rintro A B K hk ⟨d,u⟩ ⟨e,v⟩
  exact ⟨(d+e,u+v), rfl, fun r =>
    ((h.mul _ d u e v).tests (fun _ => hk _)).image (Ribbon.liftPt r)⟩

lemma Mixes.pair [PhaseLaws] [TorsionLaws] [Random.API] (h : a.Mixes b c) (x) :
    Degree.PairTensorLaw (a.degree x) (b.degree x) (c.degree x) (Sb.pair X Y) := by
  refine Meter.pair _ (a.probing x) (b.probing x) (c.probing x)
    (Filter.Eventually.of_forall (h.fires x)) torsion ?_
  simp [Degree.total, degree_top]
  exact h.total x

end Mosaic

public theorem MixtureLaw.proved [Phases] [Division] [TorsionData] [UnaryLaws]
    [PhaseLaws] [TorsionLaws] [Random.API] : MixtureLaw where
  reverse h x := pair_reverse (h.pair x)

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
