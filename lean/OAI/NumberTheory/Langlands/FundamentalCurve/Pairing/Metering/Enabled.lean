module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Merger
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Fresh
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Panel.Carries

/-! # A game enabled for pairing -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering

open CategoryTheory Forms

variable {k : Type} [Field k] [Points k] {K : Kit k}

/-- Availability of mergers and fresh parameters, uniformly across stages. -/
structure Enabled (m : Metering K) : Prop where
  valid : m.Valid
  moves : m.Moves
  fresh {n : ℕ} [NeZero n] (b : Bunch K.G.Z n) : K.Fresh b

namespace Enabled

variable {m : Metering K} (e : m.Enabled) {n n' : ℕ}

include e

theorem row (b : Bunch K.G.Z n) (r) :
    (K.full b).Carries (K.full b) m m (K.route (𝟙 _))
      (CommAlgCat.ofHom ((K.g.stage b.c).rowMap r)) :=
  ⟨_,Panel.maps_full _,e.moves.row _,rfl⟩

theorem record {u : (K.ord n').c ⟶ (K.ord n).c} (r : K.g.Plan u) :
    (K.full (K.ord n)).Carries (K.full (K.ord n')) m m (K.route u)
      (CommAlgCat.ofHom (K.g.map r)) :=
  ⟨K.ordinary u r,Panel.maps_full _,e.moves.record ..,rfl⟩

theorem column {b : Bunch K.G.Z n} {B} (F : Panel K b B)
    {pos : Fin n → Fin b.c.n} (hp : ∀ i, b.idx (pos i) = i)
    (r : K.g.Plan (b.column pos)) :
    (K.full (K.ord n)).Carries F m m (K.route (𝟙 _))
      (CommAlgCat.ofHom (K.g.map r) ≫ F.cut) :=
  ⟨K.column b _ hp r, Panel.maps_from_full ..,e.moves.record ..,rfl⟩

end Enabled

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering
