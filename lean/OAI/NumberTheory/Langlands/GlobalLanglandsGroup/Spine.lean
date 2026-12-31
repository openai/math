module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSpine
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Tower
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CoeffCorr
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.TemperAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.RealCusp
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.RecMatch.Match
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LLCAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ParamCorr
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.PicardAb.Ab
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.StExists.StAPI

/-! Automorphic+local part of the spine.

An export interface proposition for downstream blocks. Packages instances of selected
consequences for every valid P2 tower. See `SpineClosure` for the theorem; see individual closure files for the manuscript targets (not all included here).

Lighter interfaces: `LocSpine`, `GenuineSpine`. -/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

class Spine : Prop where
  base : LocSpine
  genuine {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : GenuineLocal T.K
  weak {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : WeakCorr T.K
  twist {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : TwistCorr T.K
  pu {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : Pu T.K
  corr {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : Corr T.K
  real {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : RealCuspCorr T.K
  recMatch {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : RecMatch T.K
  param {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : ParamCorr T.K
  ab {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] : PicardAb T.K

  llc : LocalReciprocityGL
  st : StExists

attribute [instance]
  Spine.base
  Spine.genuine
  Spine.weak
  Spine.twist
  Spine.pu
  Spine.corr
  Spine.real
  Spine.recMatch
  Spine.param
  Spine.ab
  Spine.llc

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
