module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Machine.Braid
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Machine structural isos
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
variable {N : Ac.{0}} {P : Palette N}
variable {m n d l : Machine P}

namespace Machine.Iso

def pair (u : Iso m n) (v : Iso d l) : Iso (m.pair d) (n.pair l) :=
  ⟨u.a.sumCongr v.a, (Ctx.Iso.relabelPair ..).symm.trans
    ((u.p.relabel (Plug.plug (fstA ..))).pair (v.p.relabel (Plug.plug (sndA ..))))⟩

def assoc (m n d : Machine P) : Iso ((m.pair n).pair d) (m.pair (n.pair d)) :=
  ⟨Equiv.sumAssoc .., (Ctx.Iso.relabelPair ..).symm.trans
    (((Ctx.Iso.relabelPair (shiftL (fstA m.A n.A) m.pins) (shiftL (sndA m.A n.A) n.pins)
      (Plug.plug (B := m.A.pair (n.A.pair d.A))
        ((fstA (m.A.pair n.A) d.A).trans
          (Equiv.sumAssoc m.A.pos n.A.pos d.A.pos).toEmbedding))).symm.pair
            (.refl (shiftL ((sndA n.A d.A).trans (sndA m.A (n.A.pair d.A))) d.pins))).trans
      ((Ctx.Iso.assoc ..).trans ((Ctx.Iso.refl _).pair (Ctx.Iso.relabelPair (shiftL (fstA n.A d.A) n.pins)
        (shiftL (sndA n.A d.A) d.pins) (Plug.plug (sndA m.A (n.A.pair d.A)))))))⟩

section
variable {α : Type}
def empt (k : Empty → α) : (Ctx.mk Shape.one k).Iso .one := .same (fun i => Empty.elim i)
private lemma empt_coh [Tensor N] (k : Empty → α) (L : α → N) :
    (empt k).coh L = IsoA.refl _ := eq_of_heq (Ctx.Iso.coh_trivial _ (fun _ => rfl) L)
end

def lunit (m : Machine P) : Iso ((Panel P .one).pair m) m :=
  ⟨Equiv.emptySum Empty _, (Ctx.Iso.relabelPair ..).symm.trans
    (((empt _).pair (.refl _)).trans (.lunit _))⟩


def runit (m : Machine P) : Iso (m.pair (Panel P .one)) m :=
  ⟨Equiv.sumEmpty _ Empty, (Ctx.Iso.relabelPair ..).symm.trans
    (((Ctx.Iso.refl _).pair (empt _)).trans (.runit _))⟩

variable [Tensor N]

private abbrev plainA (s : Shape) : Ctx Unit := ⟨s, fun _ => ()⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma assoc_coh (m n d : Machine P) :
    (assoc m n d).coh =
    (tAssoc (P.tray m.A) (P.tray n.A) (P.tray d.A)).tensor
      (tAssoc (cash m.pins) (cash n.pins) (cash d.pins)) := by
  have h : P.trayIso (assoc m n d).a = tAssoc (P.tray m.A) (P.tray n.A) (P.tray d.A) :=
    Ctx.Iso.coh_assoc (fun _ => P.root) (plainA m.A) (plainA n.A) (plainA d.A)
  rw [coh, h]
  simp only [assoc, Ctx.Iso.coh_trans, Ctx.Iso.coh_symm, Ctx.Iso.coh_relabelPair]
  erw [Ctx.Iso.coh_trans, Ctx.Iso.coh_trans, Ctx.Iso.coh_pair, Ctx.Iso.coh_pair,
    Ctx.Iso.coh_symm, Ctx.Iso.coh_assoc, Ctx.Iso.coh_relabelPair, Ctx.Iso.coh_relabelPair,
    Ctx.Iso.coh_refl, Ctx.Iso.coh_refl]
  strings!

set_option backward.isDefEq.respectTransparency.types false in
lemma pair_coh (u : Iso m n) (v : Iso d l) :
    (u.pair v).coh =
      (m.onPair d).symm.trans ((u.coh.tensor v.coh).trans (n.onPair l)) := by
  have h : P.trayIso (u.pair v).a = (P.trayIso u.a).tensor (P.trayIso v.a) :=
    Ctx.Iso.coh_pair (fun _ => P.root)
      (show (plainA m.A).Iso (plainA n.A) from ⟨u.a, fun _ => rfl⟩)
      (show (plainA d.A).Iso (plainA l.A) from ⟨v.a, fun _ => rfl⟩)
  rw [coh, h]
  simp only [pair, Ctx.Iso.coh_trans, Ctx.Iso.coh_symm, Ctx.Iso.coh_relabelPair]
  erw [Ctx.Iso.coh_pair, Ctx.Iso.coh_relabel, Ctx.Iso.coh_relabel]
  unfold coh onPair tInterchange
  strings!

set_option backward.isDefEq.respectTransparency.types false in
lemma lunit_coh (m : Machine P) :
    (lunit m).coh = (tLUnit (P.tray m.A)).tensor (tLUnit (cash m.pins)) := by
  have h : P.trayIso (lunit m).a = tLUnit (P.tray m.A) :=
    Ctx.Iso.coh_lunit (fun _ => P.root) (plainA m.A)
  rw [coh, h]
  simp only [lunit, Ctx.Iso.coh_trans, Ctx.Iso.coh_pair, Ctx.Iso.coh_symm, Ctx.Iso.coh_refl,
    Ctx.Iso.coh_relabelPair, empt_coh]
  erw [Ctx.Iso.coh_lunit]
  strings!

set_option backward.isDefEq.respectTransparency.types false in
lemma runit_coh (m : Machine P) :
    (runit m).coh = (tRUnit (P.tray m.A)).tensor (tRUnit (cash m.pins)) := by
  have h : P.trayIso (runit m).a = tRUnit (P.tray m.A) :=
    Ctx.Iso.coh_runit (fun _ => P.root) (plainA m.A)
  rw [coh, h]
  simp only [runit, Ctx.Iso.coh_trans, Ctx.Iso.coh_pair, Ctx.Iso.coh_symm, Ctx.Iso.coh_refl,
    Ctx.Iso.coh_relabelPair, empt_coh]
  erw [Ctx.Iso.coh_runit]
  strings!

end Machine.Iso
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
