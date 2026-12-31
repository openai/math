module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Venue
public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveTapeAPI

/-!
# Reading tests in a venue
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}
variable {S : WireSys B.R.N}

/- Viewed with a tape and label in the base, and a sample upstairs
(whose core contains the image of S, with S stable).
The kernels on the mapped tape must themselves be readable in S. -/
@[instance_reducible] def tapeWire {r : ℝ} {t : Tape B.P r} (v : t.Valid) {w : ℝ} (hw : 0 ≤ w) :
    B.R.N :=
  (v.neutral hw).inN

namespace Venue

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {r : ℝ} {t : Tape B.P r} {v : t.Valid} {w : ℝ}
  {e : Venue S} {s : Sample e.base.P G} {l : t.Label G}

/-- Mapped label. -/
abbrev lifted (e : Venue S) (l : t.Label G) := l.map e.m e.base.P

/-- Laws for recovery from tests. -/
structure Medium (e : Venue S) (v : t.Valid) (s : Sample e.base.P G) (l : t.Label G) :
    Prop where
  neutral (X : B.R.N) : (e.F.bundle X).Neutral
  core {X : B.R.N} (p : S.pred X) : s.Core _ (e.cut p)
  stable {X : B.R.N} (p : S.pred X) (z : TimeGroup G) : ∃ q, e.cut q = s.act _ z (e.cut p)
  tape_valid : (t.map e.m e.base.P).Valid
  label_valid : (e.lifted l).Valid
  good : (e.lifted l).source.Good s 1
  kernel {w : ℝ} (hw : 0 ≤ w) (f : Profile G) :
    ∃ q : S.pred (tapeWire v hw), e.cut q = (e.lifted l).source.ker w f

end Venue

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
