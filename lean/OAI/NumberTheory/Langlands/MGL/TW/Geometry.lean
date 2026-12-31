module

public import OAI.NumberTheory.Langlands.MGL.TW.Summability
import OAI.NumberTheory.Langlands.HeightSum
import OAI.NumberTheory.Langlands.AdelicHeight
import OAI.NumberTheory.Langlands.AdelicIwasawa
import OAI.NumberTheory.Langlands.AdelicRational

/-! # Bridge from adelic geometry to the estimates -/

namespace OAI.NumberTheory.Langlands.MGL.TW

public theorem geometry (F : Type) [Field F] [NumberField F] : Geometry F where
  height_mul := height_mul_le
  height_cont := continuous_height
  det_rat := detNorm_rat
  summable n := exists_summable_height n F
  decomp g := by simpa only [mul_assoc] using iwasawa_adel g

end OAI.NumberTheory.Langlands.MGL.TW
