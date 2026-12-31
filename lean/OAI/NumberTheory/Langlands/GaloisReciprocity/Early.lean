module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSpine
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Parity

/-! Spine interfaces through inverse step. -/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

variable [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSpine] [PeriodRings]

class PreSpine : Prop where
  arch {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : ArchAPI T.K
  satake {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : SatakeAPI T.K
  adj {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : AdjAPI T.K
  lines {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : Lines T.K
  time {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : TimeAPI T.K
  lift {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : LiftAPI T.K

class ForwardSpine : Prop extends PreSpine where
  forwardZero {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : ForwardZero T.K

class BaseSpine : Prop extends ForwardSpine where
  weak {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : Weak T.K

class InverseSpine : Prop extends BaseSpine where
  backwardZero {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : BackwardZero T.K

attribute [instance]
  PreSpine.arch
  PreSpine.satake
  PreSpine.adj
  PreSpine.lines
  PreSpine.time
  PreSpine.lift
  ForwardSpine.forwardZero
  BaseSpine.weak
  InverseSpine.backwardZero

/-- Restricted version, for compatibility with other spine steps. -/
instance BaseSpine.weakBase [BaseSpine] {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] :
    WeakBase T.K where
  all_rat e _ _ _ _ h _ := Weak.all e _ h
  all_imag e _ _ ι _ _ h := Weak.all e ι h

end OAI.NumberTheory.Langlands.GaloisReciprocity
