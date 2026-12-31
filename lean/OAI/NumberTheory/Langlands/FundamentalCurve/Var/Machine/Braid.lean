module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Rule.Structural
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Braiding machines
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac

variable {N : Ac.{0}} {P : Palette N}

namespace Machine
variable (m n : Machine P)

def braid : (m.pair n).Iso (n.pair m) :=
  ⟨Equiv.sumComm .., (Ctx.Iso.relabelPair _ _ _).symm.trans (.braid ..)⟩

lemma left_braid {d : Machine P} (i : d.Emb m) :
    (i.trans (.left m n)).trans (m.braid n).emb = i.trans (.right n m) := rfl

set_option backward.isDefEq.respectTransparency.types false in
lemma braid_coh [Tensor N] :
    (m.onPair n).hom ≫ₐ (m.braid n).coh.hom =
      (tBraid ..).hom ≫ₐ (n.onPair m).hom := by
  have h : P.trayIso (m.braid n).a = tBraid (P.tray m.A) (P.tray n.A) :=
    Ctx.Iso.coh_braid (fun _ => P.root) (Ctx.mk m.A (fun _ => ())) (Ctx.mk n.A (fun _ => ()))
  rw [Iso.coh, h]
  simp only [braid, Ctx.Iso.coh_trans, Ctx.Iso.coh_symm, Ctx.Iso.coh_relabelPair]
  erw [Ctx.Iso.coh_braid]
  unfold onPair tInterchange
  strings

end Machine
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
