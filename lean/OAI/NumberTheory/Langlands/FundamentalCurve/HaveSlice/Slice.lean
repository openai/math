module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSlice.SliceHave
import OAI.NumberTheory.Langlands.FundamentalCurve.SliceAssembly
import OAI.NumberTheory.Langlands.FundamentalCurve.FieldWaveProof
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactClosureContacts
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWaveClosure

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith

attribute [local instance]
  HaveContact.proved haveWave

public theorem HaveSlice.proved : HaveSlice := by
  have hh {B : Base} [B.Valid] (T : Tower B) [T.Valid] : SliceHaar T.K :=
    SliceHaar.of_artin T.K
  have hn {B : Base} [B.Valid] (T : Tower B) [T.Valid] : SliceNorm T.K :=
    SliceNorm.of_haar T.K
  refine { sliceHaar := hh, sliceNorm := hn, sliceLaw := ?_ }
  intro B _ T _
  have := fieldWaveContact T.K
  exact SliceLaw.of_wave T.K

end OAI.NumberTheory.Langlands.FundamentalCurve
