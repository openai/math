module

public import OAI.NumberTheory.Langlands.Port.Tensor
public import OAI.NumberTheory.Langlands.Port.TensorEnd
import OAI.NumberTheory.Langlands.Ctx.Emb.PositionPair
import OAI.NumberTheory.Langlands.Port.Laws
import OAI.NumberTheory.Langlands.Ctx.Coherence
import OAI.NumberTheory.Langlands.AcBasic

/-! # Swapping the right copies -/

public section

namespace OAI.NumberTheory.Langlands.Port

open scoped Ac
open Ctx

variable {C : Ac} [Tensor C]

/-- Instead of installing into the middle, install on the outer wires then swap. -/
theorem swap (X Y : C) :
    ((inl X Y).tensor (refl Y)).trans
      (.ofIso (((inr X Y).tensor (refl Y)).insertIso (tBraid Y Y))) =
    inl (X ⊗ₒ Y) Y := by
  let x := leaf X
  let y := leaf Y
  let L : C → C := id
  have hr : (inr X Y).tensor (refl Y) =
      (inr X (Y ⊗ₒ Y)).trans (.ofIso (tAssoc X Y Y).symm) := by
    have h : (Emb.inr x y).pair (.refl y) =
        (Emb.inr x (y.pair y)).trans (Iso.assoc x y y).symm.emb := by
      apply Emb.ext; rintro (_ | _) <;> rfl
    simpa only [Emb.port_pair, Emb.port_inr, Emb.port_refl, Emb.port_trans,
      Iso.port_emb, Iso.coh_symm, Iso.coh_assoc] using! congrArg (Emb.port · L) h
  rw [hr, insertIso_trans, insertIso_inr, insertIso_ofIso, IsoA.symm_symm]
  let e := (Iso.assoc x y y).trans
    (((Iso.refl x).pair (Iso.braid y y)).trans (Iso.assoc x y y).symm)
  have h : ((Emb.inl x y).pair (.refl y)).trans e.emb =
      Emb.inl (x.pair y) y := by
    apply Emb.ext; rintro (_ | _) <;> rfl
  simpa only [Emb.port_trans, Emb.port_pair, Emb.port_inl, Emb.port_refl,
    Iso.port_emb, e, Iso.coh_trans, Iso.coh_assoc, Iso.coh_pair, Iso.coh_refl,
    Iso.coh_braid, Iso.coh_symm] using! congrArg (Emb.port · L) h

variable {X Y : C}

theorem ofIso_trans_port (e : IsoA X X) (p : Port X Y) :
    (ofIso e).trans p = p.trans (.ofIso (p.insertIso e)) := by
  obtain ⟨P,i,rfl⟩ := p.exists_mk
  rw [trans_ofIso_mk, trans_mk_ofIso]
  exact congrArg (mk P) (IsoA.ext (hom_insert_mk _ _ _).symm)

end OAI.NumberTheory.Langlands.Port
