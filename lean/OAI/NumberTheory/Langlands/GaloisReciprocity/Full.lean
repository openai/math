module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Early
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Isobar

/-! Full spine interfaces. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

variable [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSpine] [PeriodRings]

class SplitSpine : Prop extends InverseSpine where
  split {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : SplitTrace T.K

class WeakSpine : Prop extends SplitSpine where
  away {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : AwayTrace T.K
  backward {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : Backward T.K

class ArchSpine : Prop extends WeakSpine where
  archMatch {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : ArchMatch T.K

class ReciprocitySpine [LocalWDData] : Prop extends ArchSpine where
  fin {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : FinMatch T.K
  isobar : IsobarReciprocity

attribute [instance]
  SplitSpine.split
  WeakSpine.away
  WeakSpine.backward
  ArchSpine.archMatch
  ReciprocitySpine.fin
  ReciprocitySpine.isobar

end OAI.NumberTheory.Langlands.GaloisReciprocity
