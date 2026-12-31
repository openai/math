module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt.Sunset
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak.Ringing
public import OAI.NumberTheory.Langlands.FundamentalCurve.UnaryTape
public import OAI.NumberTheory.Langlands.ToProfile

/-!
An outer packet at full stage, generic and observed in the window χ,v.
Coordinate `true` denotes moving.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak

open Level TimeGroup Filter _root_.Topology ArithmeticIntersections
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] (T : Tower B) [SecondCountableTopology T.K]

structure Boat where
  atlas : T.Atlas
  valid : atlas.Valid
  unit : atlas.Unit
  P : Pattern (roof T).Z
  prof : P.IsProfile
  χ : (roof T).CompactPt
  v : ℝ
  pos : 0 < v

attribute [instance] Boat.valid Boat.unit

namespace Boat

open Berth

variable {T} [T.Valid] (b : Boat T)

abbrev width : NNReal := ⟨b.P.mass, b.P.mass_nonneg⟩

abbrev wrap := b.atlas.isTape.wire b.width

abbrev box := (roof T).unary.toRankPP.pull (tRight b.wrap)

abbrev bar (H : Pattern (roof T).Z) :=
  b.atlas.isTape.kernel b.width H.toProfile

abbrev plaque (H : Pattern (roof T).Z) (X : B.R.N) : b.box.pred X :=
  (roof T).unary.ten.lcyl X (b.bar H)

abbrev still {X} (p : (roof T).unary.pred X) : b.box.pred X :=
  (roof T).unary.ten.cyl b.wrap p

abbrev moving {X} (p : (roof T).unary.pred X) : b.box.pred X :=
  b.atlas.isTape.jet b.width b.P.toProfile p

abbrev stay {X Y : B.R.NG} (f : Mor X Y) :=
  b.still ((roof T).panel f)

abbrev go {X Y : B.R.NG} (f : Mor X Y) :=
  b.moving ((roof T).panel f)

variable [RankQuotients.{0}] {γ : Ultrafilter (Scene T)}

abbrev now := (b.χ.read b.v).toRankPP.pull (tRight b.wrap)

abbrev thenAt (z : (roof T).Z) (i : Scene T) :=
  (scenePt i).read (Payload.pulse b.P z i)

abbrev echo (z : (roof T).Z) (i : Scene T) :=
  (b.thenAt z i).toRankPP

abbrev cabin (z : (roof T).Z) (i : Scene T) :
    Cabin (roof T).wires (roof T).house (b.echo z i) :=
  (scenePt i).cabin _

structure Link (γ : Ultrafilter (Scene T)) extends Channel γ b.box b.echo where
  stay {X Y : B.R.NG} (f : Mor X Y) :
    rel (b.stay f) (fun z i => (b.cabin z i).view f)
  go {X Y : B.R.NG} {f : Mor X Y} (hf : (roof T).wires.rat f) :
    rel (b.go f) (fun z i => (b.cabin z i).view ((roof T).wires.score.tr (z / i.jump) f))
  tab {H} (h : H ≤ b.P) (X) :
    rel (b.plaque H X) (fun z i => (b.thenAt z i).mark (Payload.pulse H z i) X)
  codim {H} (h : H ≤ b.P) : gap ⊤ (b.bar H) = H.mass

variable [(roof T).CompactLaws] [(roof T).CompactReadLaws]

abbrev see : Obs b.box b.now := (b.χ.glass b.v).pull _
abbrev hint : Obs b.box b.box := b.χ.gloss.pull _

variable {b} in
abbrev Link.payload (l : b.Link γ) :
    Payload (roof T).wires (roof T).house γ where
  S := b.box
  U := b.now
  σ := b.see
  tab H X := b.plaque H ((roof T).house X)
  fix := b.stay
  T := b.echo
  cabin := b.cabin
  ch := l.toChannel

end Boat

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak
