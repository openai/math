module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Flash

/-! Change of explicit representatives -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


namespace Eyeline

open Pocket

variable {S E C : Ac.{0}} [Tensor S] {F : AF S E} {A : Active F}
    {T : Store.{0}} {d : Stored T A} {r : T.Region} {x : Player (unit d r) C}
    (a : Eyeline x) {X : S}

def wr (i : IsoA X a.wire) : AI (spool d r X).act (spool d r a.wire).act where
  app _ := F.iso ((tRight _).iso i)
  natural f := A.wl_natural i.hom f.1

@[implicit_reducible]
def respool (i : IsoA X a.wire) : Eyeline x where
  view := a.view
  wire := X
  fb := {
    run := (a.wr i).trans a.fb.run
    naked := (F.iso i).trans a.fb.naked
    unit := by
      change F.map (tRUnit _).hom ≫ₐ F.map i.hom ≫ₐ _ =
        (_ ≫ₐ (a.fb.run.app _).hom) ≫ₐ _
      erw [← Mor.seq_assoc, ← F.map_seq, ← tRUnit_nat, F.map_seq,
        Mor.seq_assoc,a.fb.unit,← Mor.seq_assoc]
      rfl
  }

end Eyeline


namespace Flash

open DG Pocket Recast

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
    {H : Ac.{0}} [Tensor H] [Abel H] [Measured H] [TensorMeasured H]
    {E : Ac.{0}} [Abel E] [Measured E]
    {F : AF (world U H) E} {A : Active F}
    {T : Store.{0}} {d : Stored T A} {r : T.Region}
    {C : DGCat.{0}} [Stable C] {x : Player (unit d r) C.triCat.ac}
    {K : BUP U (fun _ => C)}

variable {m : Reel x K} {z : Recast F} {a : Eyeline x}
  (t : Flash m z a) {X : world U H} (i : IsoA X a.wire)

def respool : Flash m z (a.respool i) :=
  ⟨t.via,t.square⟩

lemma speed_respool :
    (t.respool i).speed.hom = z.loc.map (F.map i.hom) ≫ₐ t.speed.hom := by
  change z.loc.map (F.map i.hom ≫ₐ _) ≫ₐ _ = _
  erw [z.loc.map_seq,Mor.seq_assoc]
  rfl

lemma upright_respool (h : t.Upright) (l : z.Legal r) :
    (t.respool i).Upright := by
  intro s
  erw [speed_respool,← Mor.seq_assoc, ← z.scalar_nat _ _ _ l i.hom,
    Mor.seq_assoc, h s, ← Mor.seq_assoc]
  rfl

end Flash

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
