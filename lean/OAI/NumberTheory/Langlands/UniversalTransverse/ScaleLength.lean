module

public import OAI.NumberTheory.Langlands.StableWire
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.SplitExact
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.CategoryTheory.Langlands.TensorScaling

/-!
# Length preservation implies exactness in the transverse setting
-/

namespace OAI.NumberTheory.Langlands.UniversalTransverse

open CategoryTheory.Langlands

open scoped Ac

variable {A B : Ac} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
  [Tensor B] [Abel B] [Measured B] [TensorMeasured B]

public theorem scales_of_length (t : UniversalTransverse (len A)) {F : TFun A B}
    (h : ∀ X, len B (F X) = len A X) :
    F.Scales 1 := by
  refine AF.scales_one_iff.mpr ⟨?_, h⟩
  intro X Y Z f g e
  have c := t.compresses (j := .id A) fun _ => rfl
  have := c.neBot
  obtain ⟨W, m, s⟩ := ((batteryFilter.mass _).and
    (c.epi ((TFun.id A).covered Y) e.epic)).exists
  have a := (tRight_exact W e).map_of_split s F.toAF
  have pos : 0 < len B (F W) := by rw [h, m]; exact zero_lt_one
  let i : AI (F.toAF.seq (tRight (F W))) ((tRight W).seq F.toAF) :=
    ⟨fun U => F.mul U W, fun q => by simpa only [F.map_aid] using! F.mul_nat q (aid W)⟩
  exact AF.Faithful.of_map_shortExact ((tRight_scales (F W)).faithful pos)
    (a.of_iso _ _ _ (i.symm.natural f) (i.symm.natural g))

end OAI.NumberTheory.Langlands.UniversalTransverse
