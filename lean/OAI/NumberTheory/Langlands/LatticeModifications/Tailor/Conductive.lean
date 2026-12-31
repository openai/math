module

public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry
public import OAI.NumberTheory.Langlands.WireSys.FromFlat

/-!
# Conduction of specialized arrows to an actor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

open Supply Dust

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {W : WireSys B.N}

namespace Tailor

variable (x : Tailor W)

/-- A cut on the source is viewed via the specializations. We require:
* flatness on a subsystem of the target (so that transverse charts remain charts),
* when all views see graphs, these are induced by a common passive arrow.

With independence of the source these conditions suffice to make the charts. -/
structure Conductive : Prop where
  independent : W.Independent
  flat (v : x.a.View) {X} (p : W.op.pred X) :
    (x.port v).sys.FromFlat ((x.special v).sp p)
  graph {X Y : B.N.op} (p : W.op.pred (bip X Y))
    (f : ∀ v, Mor ((x.a.eye v).eval (x.wire X)) ((x.a.eye v).eval (x.wire Y))) :
    (∀ v, (x.special v).sp p =
      (x.port v).tag ((x.wire.toAF.seq (x.a.eye v).eval).graphSb (f v))) →
    ∃ g : Mor (x.wire X) (x.wire Y), ∀ v, (x.a.eye v).eval.map g = f v

end Tailor
end OAI.NumberTheory.Langlands.LatticeModifications
