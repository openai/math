module

public import OAI.NumberTheory.Langlands.FundamentalCurve.ActiveTapeAPI

/-!
# Extensions of active realizations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

namespace Active

variable (e : T.Active y)

/-- An extension realized on the same wires. -/
structure Extension (S : WireSys B.R.N) where
  emb : S.Emb (e.R.wireOver e.F)
  extend : (T.prod J).Emb S
  comp : emb.comp extend = e.emb

namespace Extension

variable {e} {S : WireSys B.R.N} (E : e.Extension S)

@[instance_reducible]
def model : S.ArithModel := ⟨e.R,e.F,E.emb⟩

theorem extends_cut (p : (T.prod J).pred X) :
    E.model.cut (E.extend p) = e.cut p :=
  show (E.emb.comp E.extend) p = e.emb p from E.comp ▸ rfl

/-- Horizontal, invariant. -/
class Invariant : Prop where
  core {X : B.R.N} (p : S.pred X) : e.tower.sample.Core (e.F.bundle X) (E.model.cut p)
  act {X : B.R.N} (p : S.pred X) (z : T.Z) :
    ∃ q, E.model.cut q = e.tower.sample.act (e.F.bundle X) z (E.model.cut p)

theorem core [E.Invariant] (p : S.pred X) :
    e.tower.sample.Core (e.F.bundle X) (E.model.cut p) :=
  Invariant.core p

end Extension

/-- Identity extension. -/
@[instance_reducible]
def self : e.Extension (T.prod J) := ⟨e.emb,.id _,rfl⟩

end Active
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
