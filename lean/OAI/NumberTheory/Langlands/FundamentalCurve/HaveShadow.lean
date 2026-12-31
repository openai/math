module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.MeanBound
public import OAI.NumberTheory.Langlands.FundamentalCurve.Debit
public import OAI.NumberTheory.Langlands.FundamentalCurve.PureScalar
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Interchange
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.FrameScreen
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Pencil
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Wired
public import OAI.NumberTheory.Langlands.DiffusePencil
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Compress
public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Wired
public import OAI.NumberTheory.Langlands.FundamentalCurve.WindowDepth
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSpot
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowField
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.HaveConsole

/-! # Extra laws at a level -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

namespace Tower.Level

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K]

class ExtraScores (L : T.Level) : Prop where
  reg : L.wires.Regular
  tail : L.wires.Tail
  syl : L.wires.Sylvester
  long : L.wires.LongView
  mean : L.wires.MeanBound
  purePair : L.wires.PurePair
  wireDebit : L.wires.HasDebit
  hasDebit : Scores.HasDebit B.model L.score

attribute [instance] ExtraScores.reg ExtraScores.tail ExtraScores.syl ExtraScores.long ExtraScores.mean

export ExtraScores (purePair wireDebit hasDebit)

variable (L : T.Level) [L.CoreScores] [L.ExtraScores]

instance : L.score.Regular := L.frame_good.regular
instance : L.score.Tail := L.frame_good.tail
instance : L.score.Sylvester := L.frame_good.sylvester
instance : L.score.LongView := L.frame_good.longView
instance : L.score.MeanBound := L.frame_good.meanBound

theorem pureScalar : Scores.PureScalar B.model L.score := L.frame_good.pureScalar L.purePair

end Tower.Level

class HaveExtraScores : Prop where
  extra {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] (L : T.Level) : L.ExtraScores

attribute [instance] HaveExtraScores.extra

end OAI.NumberTheory.Langlands.FundamentalCurve
end

/-! # Spectators, packing and pencil supply -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Shadow Cardinal
open scoped Ac

namespace Tower.Level

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K]

class Supply (L : T.Level) : Prop where
  stable : L.frame.screen.Stable
  inter : L.wires.Interchange
  pack {ι : Type} (X : ι → L.wires.C)
      (small : #ι ≤ 𝔠) (pos : ∀ i, 0 < L.wires.size (X i)) :
    ∃ Z, L.wires.size Z = 1 ∧ ∀ i, ∃ Y, 0 < L.wires.size Y ∧
      ∃ e : IsoA (X i ⊗ₒ Y) Z, L.wires.score.Clear e.hom
  diffuse_wire : ∃ X, L.wires.size X = 1 ∧
    ∃ f : Mor X X, f.Diffuse ∧ L.wires.score.Clear f
  diffuse : B.model.HasDiffuse L.score
  merges {M : Type} (P : Stage (fun _ : M => B.model)) : L.frame.Amplifies P →
    P.Merges L.frame.CleanFold
  merges_reader {M : Type} {m : M → Model B.k B.pool}
      (R : (a : M) → L.frame.Reader (m a)) (P : Stage m) :
    Wires.Frame.ReaderAmplifies R P →
    P.Merges (fun f => Wires.Frame.Compatible R f.row f.atModel)

export Supply (stable pack diffuse_wire diffuse merges merges_reader)

attribute [instance] Supply.inter

end Tower.Level

class HaveSupply : Prop where
  pencils (B : Base) [B.R.NeutralTensor] : B.model.Pencils
  diffuse (B : Base) [B.Valid] [B.R.NeutralTensor] :
    ∃ X : B.R.N, B.R.rank (B.R.nGen X) = 1 ∧ ∃ f : Mor X X, f.Diffuse
  supply {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] (L : T.Level) : L.Supply

attribute [instance] HaveSupply.pencils HaveSupply.supply

end OAI.NumberTheory.Langlands.FundamentalCurve
end

/-! # Compression API -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

namespace Tower.Level

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K]

theorem wireStrict_iff (L : T.Level) [L.CoreScores] {X Y : B.R.NG} (f : Mor X Y) :
    L.WireStrict f ↔ L.wires.score.Strict f := by
  constructor
  · rintro ⟨g, h, rfl⟩
    exact (L.strict_liftArrow _).mpr h
  · intro h
    obtain ⟨g, -, rfl⟩ := h.rat
    exact ⟨_, (L.strict_liftArrow _).mp h, rfl⟩

end Tower.Level

class HaveCompression : Prop where
  compress {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] (L : T.Level) : L.Compress
  kerSplit {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid]
    [SecondCountableTopology T.K] (L : T.Level) : L.wires.KerSplit

namespace Tower.Level
export HaveCompression (compress kerSplit)

end Tower.Level
end OAI.NumberTheory.Langlands.FundamentalCurve
end

/-!
# Composite API for wire scores and packing

Does **not** include gates/unary results.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

class HaveShadow : Prop extends HaveLevelScores, HaveExtraScores, HaveManyScalars,
  HaveScalarClosure, HaveSupply, HaveCompression, HaveWindowDepth, HaveSpot,
  Shadow.HaveConsole
