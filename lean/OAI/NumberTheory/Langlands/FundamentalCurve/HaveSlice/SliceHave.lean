module

public import OAI.NumberTheory.Langlands.SliceHaar
public import OAI.NumberTheory.Langlands.FundamentalCurve.ContactHave

/-!
# Prime-slice laws on the tower
-/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve

/-- Slice laws at positive degree, for any number field. -/
class HaveSlice : Prop extends HaveContact where
  sliceHaar {B : Base} [B.Valid] (T : Tower B) [T.Valid] : SliceHaar T.K
  sliceNorm {B : Base} [B.Valid] (T : Tower B) [T.Valid] : SliceNorm T.K
  sliceLaw {B : Base} [B.Valid] (T : Tower B) [T.Valid] : SliceLaw T.K

attribute [instance] HaveSlice.sliceHaar HaveSlice.sliceNorm HaveSlice.sliceLaw

end OAI.NumberTheory.Langlands.FundamentalCurve
