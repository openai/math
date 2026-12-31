module

public import OAI.NumberTheory.Langlands.MotionWeil
public import OAI.NumberTheory.Langlands.PicardTrace
public import OAI.NumberTheory.Langlands.Stabilizers
public import OAI.NumberTheory.Langlands.WaveTower

/-!
# Idelic quotients and Weil map for a tower

Spine for P2 `fc:picard:theorem` and `fc:picard:wave`.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open GlobalLanglandsGroup

section

variable [HaveStabilizers] {B : Base} [B.Valid] (T : Tower B) [T.Valid]

/-- The Picard maps of a tower. Chosen here already under HaveStabilizers;
properties in HavePicard. -/
instance : HasPicard T.K :=
  haveI : Nonempty (HasPicard T.K) := ⟨⟨fun _ => 1⟩⟩
  Classical.epsilon fun _p => PicardLoc T.K

theorem Tower.picardLoc_of_exists
    (h : ∃ _p : HasPicard T.K, PicardLoc T.K) :
    PicardLoc T.K :=
  Classical.epsilon_spec h

end

class HavePicard : Prop extends HaveStabilizers where
  loc {B : Base} [B.Valid] (T : Tower B) [T.Valid] : PicardLoc T.K
  finite {B : Base} [B.Valid] (T : Tower B) [T.Valid] : PicardFinite T.K
  laws {B : Base} [B.Valid] (T : Tower B) [T.Valid] : PicardLaws T.K

class HaveWeilMap : Prop extends HavePicard where
  has {B : Base} [B.Valid] (T : Tower B) [T.Valid] : HasWeilMap T.K

class HavePicardTrace : Prop extends HavePicard where
  trace {B : Base} [B.Valid] (T : Tower B) [T.Valid] : PicardTrace T.K

class HavePicardWave : Prop extends HavePicard where
  wave {B : Base} [B.Valid] (T : Tower B) [T.Valid] : PicardWave T.K

attribute [instance] HavePicard.loc HavePicard.finite HavePicard.laws
  HaveWeilMap.has HavePicardTrace.trace HavePicardWave.wave

end OAI.NumberTheory.Langlands.FundamentalCurve
