module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.GenuineSpine
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocCompatible.Compatible
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocPlaced.Placed
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSM1.SM1
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Smooth
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocMackey.Mackey
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocPicard.Loc
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Transfer

/-! Spine, cutting with no automorphic vocabulary. Includes
transfer from any tower to any other. See `SpineClosure`. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

class LocSpine : Prop where
  base : GenuineSpine
  compatible {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : LocCompatible T.K
  placed {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : LocPlaced T.K
  sm1 {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : LocSM1 T.K
  smooth {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : LocSmoothSM1 T.K
  mackey {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : LocMackey T.K
  picard {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : LocPicard T.K
  transfer {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid]
    {B' : Base} [B'.Valid] (T' : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B') [T'.Valid] : Transfer T.K T'.K

attribute [instance]
  LocSpine.base
  LocSpine.compatible
  LocSpine.placed
  LocSpine.sm1
  LocSpine.smooth
  LocSpine.mackey
  LocSpine.picard
  LocSpine.transfer

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
