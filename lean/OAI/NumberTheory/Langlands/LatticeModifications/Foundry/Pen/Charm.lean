module

public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.Glass
public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.Pen

/-!
# The global ink selector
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

namespace Pen

variable (P : g.Pen W) {r r' : (B.script S W).Record}

def charm (w : Sigils) (p : W.pred ((B.lib S).v w)) : Slice (P.H (g.coin w)) :=
  pearl P.H P.T (g.tooth w) (P.e (W.toOp _ p))

def initial (r : (B.script S W).Record) : Chart (g.mill r.tray) P.H where
  base A := P.charm (A.withZoom r.tray.badgeZoom) (r.plan _)
  signed _ := .full _

def piece (r : (B.script S W).Record) : Chart (g.mill r.tray) P.H :=
  enamel (m := g.unbaked r.tray) (r := g.back) P.T g.rank (P.initial r)

/-- Charm properties. -/
structure Charms (w : Sigils) (p : W.pred ((B.lib S).v w)) (a : Slice (P.H (g.coin w))) :
    Prop where
  split : a.Split
  ker : P.T.pre a.down ⊥ = P.e (g.dye w p)
  paint : ∃ (X : B.N.op) (f : Mor X _), (g.pinFlag w).mem f ∧ ArrowEq a.up (P.H.map f)

theorem tooth_good (w : Sigils) (n : w.Nonempty) :
    (g.tooth w).Good (P.T.pull P.H).op.mass := by
  have h : (P.T.pull P.H).op.mass = fun X => g.rank X.unop :=
    funext fun X => ((P.T.pull P.H).mass_op X.unop).trans (congrFun P.mass _)
  rw [h]
  exact P.fuel.page w n

theorem charms (w : Sigils) (p : W.pred ((B.lib S).v w)) (h : w = ∅ → p = ⊥ ∨ p = ⊤) :
    P.Charms w p (P.charm w p) := by
  have s : Pearl P.H P.T (g.tooth w) (P.e (W.toOp _ p)) (P.charm w p) := by
    apply pearl_good _ _ _ _ P.write
    rcases Finset.eq_empty_or_nonempty w with n | n
    · right
      rcases h n with rfl | rfl
      · exact .inr (P.e.app_top)
      · exact .inl (P.e.app_bot)
    · exact .inl (P.tooth_good _ n)
  exact ⟨s.split, s.pre.trans (P.e.app_cyl _ _).symm, s.paint⟩

end Pen

end Foundry

end OAI.NumberTheory.Langlands.LatticeModifications
