module

public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.Glass

/-!
# What to export to an actor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

open Supply Dust

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {W : WireSys B.N}

open Fabric

namespace Foundry

/-- What does each observation see? -/
abbrev Spot (W : WireSys B.N) (A : Armor) (L : TFun B.N.op A.B.N) :=
  ∀ v X, W.op.pred X → Sb ((A.eye v).eval (L X))

abbrev spots (x : Tailor W) : Spot W x.a x.wire :=
  fun v _ p => (x.special v).sp p

structure Outcome (g : Foundry B S) (W : WireSys B.N) (A : Armor)
    (L : TFun B.N.op A.B.N) where
  card (r : (B.script S W).Record) : Chart (g.mill r.tray) L
  pin (w : Sigils) (p : W.pred ((B.lib S).v w)) : Mor (L (g.coin w)) (L (g.coin w))

namespace Outcome

variable {A : Armor} {L : TFun B.N.op A.B.N}
  (s : Outcome g W A L) (see : Spot W A L)

instance : Nonempty (Outcome g W A L) :=
  ⟨⟨fun _ => ⟨fun _ => .full _, fun _ => .full _⟩, fun _ _ => 0⟩⟩

structure Pins (w : Sigils) (p : W.pred ((B.lib S).v w)) : Prop where
  idem : s.pin w p ≫ₐ s.pin w p = s.pin w p
  range (v) : ((A.eye v).eval.map (s.pin w p)).range = see v _ (g.dye w p)
  ker : ∃ X, ∃ f : Mor X (g.coin w), (g.pinFlag w).mem f ∧
    ∀ v, ((A.eye v).eval.map (s.pin w p)).ker = ((A.eye v).eval.map (L.map f)).range

structure Card (r : (B.script S W).Record) : Prop where
  valid : (s.card r).Valid r.tray.badges
  flat : (s.card r).weave.Flat r.tray.badges
  firm (v) : (s.card r).weave.Firm r.tray.badges (A.eye v).toll
  positive (D : Badges) :
    ∃ X, ∃ f : Mor X _, (g.glass.pages r.tray D).mem f ∧ ∀ v,
      ((A.eye v).eval.map ((s.card r).base D).up).range =
        ((A.eye v).eval.map (L.map f)).range
  negative (c : Cell Badge) : c.Fits r.tray.badges →
    ∃ X, ∃ f : Mor _ X, (g.glass.columns r.tray c).mem f ∧ ∀ v,
      let p := ((s.card r).col c).proj
      ((A.eye v).eval.map (p ≫ₐ ((s.card r).signed c).down)).ker =
        ((A.eye v).eval.map (p ≫ₐ L.map f)).ker
  ker v (D : Badges) :
    ((A.eye v).eval.map ((s.card r).π D)).ker = see v _ (g.raw W r D)
  mark v (c : Cell Badge) : c.Fits r.tray.badges →
    ((A.eye v).eval.map ((s.card r).cob c)).ker = see v _ (g.ink W r c)

structure Good : Prop where
  pins (w p) : (w = ∅ → p = ⊥ ∨ p = ⊤) → s.Pins see w p
  card {r} : r.Sound → s.Card see r
  agree {r r'} : r'.Sound → r'.Enlarges r →
    Chart.Agrees r.tray.badges (s.card r) (s.card r')

end Outcome

end Foundry

end OAI.NumberTheory.Langlands.LatticeModifications
