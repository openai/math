module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.Comparison
public import OAI.NumberTheory.Transcendence.Deep.Integral.Tate

/-! The period zigzag on a single good pair. -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace OAI.NumberTheory.Transcendence.Deep.Period
open Cell Deligne Weave Geo Arith.Local

attribute [local irreducible] Deligne.extend Deligne.extendMap Deligne.unit Deligne.fullUnit
  CxSh.Arrow.rg CxSh.Hom.rg CxSh.god
  Coeffs.Arrow.hcell TraySh.U TraySh.U.map PM.tray

attribute [local implicit_reducible] SnPair.openF

variable {p : ℕ} [Fact p.Prime] (B : Sn p) (i : ℤ)

abbrev getOne (P : (Sch p)ᵒᵖ ⥤ Cx) :
    ((single B.U).coh P).H i ≃+ (P.obj (op B.U)).H i :=
  Cx.isoH (cohSingleIso P B.U) i

lemma getOne_nat {P : (Sch p)ᵒᵖ ⥤ Cx} {Q : (Sch p)ᵒᵖ ⥤ Cx} (f : Cx.NatX P Q) (x) :
    getOne B i Q (((single B.U).cohNat f).H i x) =
      (f.app (op B.U)).H i (getOne B i P x) :=
  Cx.square_H_apply (cohSingleIso_nat _ f _) x

def sendOne (P : (Sn p)ᵒᵖ ⥤ Cx) (x : (P.obj (op B)).H i) :
    ((single B.U).coh (extend P)).H i :=
  (getOne B i (extend P)).symm (((Deligne.unit P).app (op B)).H i x)


lemma nat_send {P : (Sn p)ᵒᵖ ⥤ Cx} {Q : (Sch p)ᵒᵖ ⥤ Cx}
    (f : Cx.NatX (extend P) Q) (x) :
    getOne B i Q (((single B.U).cohNat f).H i (sendOne B i P x)) =
      (((restrictMap f).comp (Deligne.unit P)).app (op B)).H i x := by
  rw [getOne_nat, sendOne, AddEquiv.apply_symm_apply,
    Cx.NatX.comp_app, Cx.Hom.comp_H]
  rfl

lemma sendOne_nat {P : (Sn p)ᵒᵖ ⥤ Cx} {Q : (Sn p)ᵒᵖ ⥤ Cx}
    (f : Cx.NatX P Q) (x) :
    ((single B.U).cohNat (extendMap f)).H i (sendOne B i P x) =
      sendOne B i Q ((f.app (op B)).H i x) := by
  apply (getOne B i _).injective
  rw [nat_send, unit_naturality, Cx.NatX.comp_app, Cx.Hom.comp_H,
    sendOne, AddEquiv.apply_symm_apply]
  rfl

lemma sendOne_full (P : (Sch p)ᵒᵖ ⥤ Cx) (x) :
    sendOne B i (restrictBasis P) (getOne B i P x) =
      ((single B.U).cohNat (fullUnit P)).H i x := by
  apply (getOne B i _).injective
  rw [getOne_nat, sendOne, AddEquiv.apply_symm_apply, ← restrict_fullUnit]; rfl

abbrev here {S T : Sites (Sn p)} {P : TrayCoeffs S} {Q : TrayCoeffs T}
    {f : T.Map S} (u : TrayCoeffs.Map f P Q) :=
  (u.app B).cdga.cx.rg.H i

lemma witness_single (L : ℕ)
    (x : ((Log (Qpbar p)).obj (op B)).H i)
    (z : ((SSeries p L).obj (op B)).H i)
    (a : (A p L).hcell (single B.U) i)
    (e : here B i (snBasic p L) z = (((logTruncate p L).app (op B)).H i) x)
    (d : here B i (sn p L) z = (R p L).hSingle B.U i ((loc p L).hcell _ i a))
    {t} (h : Stamp p L _ i a t) :
    Witness p L _ i (singleFromLog i B x) (PP.pay L t) := by
  refine ⟨sendOne B i _ x, ?_, sendOne B i _ z, ?_, Reaches.right ?_ h⟩
  · apply (singleD i B.U).injective
    rw [singleD_singleFromLog, Cx.NatX.snAt, ← log_unit p L]
    exact nat_send B i (fromLog p L) x
  · exact (sendOne_nat B i (snBasicMap p L) z).trans
      ((congrArg (sendOne B i _) e).trans (sendOne_nat B i (logTruncate p L) x).symm)
  · exact (sendOne_nat B i (snSeries p L) z).trans
      ((congrArg (sendOne B i _) d).trans (sendOne_full B i (RSeries p L) _))

end OAI.NumberTheory.Transcendence.Deep.Period
