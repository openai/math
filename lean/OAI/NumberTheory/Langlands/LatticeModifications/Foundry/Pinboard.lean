module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tailor.Conductive

/-!
# Peg projectors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

open Supply Dust

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {W : WireSys B.N}

namespace Foundry

variable (g)

/-- Currency for a sigil word. -/
abbrev coin (w : Sigils) := g.lib.v w

abbrev dye (w : Sigils) (p : W.pred ((B.lib S).v w)) : W.op.pred (g.coin w) :=
  W.op.ten.cyl _ (W.toOp _ p)

/-- Common pinboard. -/
structure Pinboard where
  flag (w : Sigils) : InChain (g.coin w)
  peg₀ {W : WireSys B.N} (x : Tailor W) (w : Sigils) (p : W.pred ((B.lib S).v w)) :
    Mor (x.wire (g.coin w)) (x.wire (g.coin w))

variable {g}

namespace Pinboard

variable (b : g.Pinboard) (x : Tailor W) (w : Sigils) (p : W.pred ((B.lib S).v w))

def peg : Mor (x.wire (g.coin w)) (x.wire (g.coin w)) :=
  b.peg₀ { x with seed := ⊥, test := ⊥ } w p

structure Fits : Prop where
  idem : b.peg x w p ≫ₐ b.peg x w p = b.peg x w p
  range (v) : (x.port v).tag (((x.a.eye v).eval.map (b.peg x w p)).range)
    = (x.special v).sp (g.dye w p)
  ker : ∃ X, ∃ f : Mor X (g.coin w), (b.flag w).mem f ∧
    ∀ v, ((x.a.eye v).eval.map (b.peg x w p)).ker =
      ((x.a.eye v).eval.map (x.wire.map f)).range


def Good : Prop :=
  ∀ {W : WireSys B.N} (x : Tailor W), x.Conductive → W.op.mass = g.rank →
    ∀ w p, (w = ∅ → p = ⊥ ∨ p = ⊤) → b.Fits x w p

instance : Nonempty g.Pinboard :=
  ⟨⟨fun _ => ⟨fun _ => False, fun h => h.elim⟩, fun _ _ _ => 0⟩⟩

end Pinboard

def pinboard (g : Foundry B S) : g.Pinboard :=
  Classical.epsilon Pinboard.Good

end Foundry
end OAI.NumberTheory.Langlands.LatticeModifications
