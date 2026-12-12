module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPOmega
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPAction
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPDR

/-! Operations through the comparison to log de Rham. -/

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep.Period

open Arith.Local Weave LogFam

attribute [local irreducible] TraySh.U TraySh.U.map TraySh.trunc
  Coeffs.Arrow.hcell CxSh.Arrow.rg CxSh.god CxSh.Hom.rg

variable (p : ℕ) [Fact p.Prime]

abbrev Ωc : Coef (sites (snF p)) :=
  fun _ => coeffs (snF p)

abbrev Ωbc : Coef (sites (snF p)) :=
  fun L => (snBrutal p L).cdga.cx

abbrev Ωres (g : GQp p) :=
  omegaMap (permits p) (permits_sn (snBC g)) g.toRingHom (snTwist g)

abbrev aΩ : CAction snBC (Ωc p) where
  res _ g := (snTwist g).coeffArrow
  cup _ := (forms (snF p)).cup

abbrev aΩb : CAction snBC (Ωbc p) where
  res h g := ((Ωres p g).truncMap h).arrow.cxOver (snBC g)
  cup L := (snBrutal p L).cdga.cup

abbrev truncC : (Ωc p).Map (Ωbc p) :=
  fun L => ((snOmega p).toTrunc L).arrow.cdga.cx

abbrev basicC : (Sc p).Map (Ωbc p) :=
  fun L => (snBasic p L).arrow.cdga.cx

lemma truncC_maps : CMaps (aΩ p) (aΩb p) (truncC p) where
  cup L := ((snOmega p).toTrunc L).arrow.cdga.cup
  res {L K} h g := TrayCoeffs.Arrow.cx_square
    (u := (Ωres p g).arrow)
    (v := (((snOmega p).toTrunc K).reindex (snBC g)).arrow)
    (w := ((snOmega p).toTrunc L).arrow)
    (x := ((Ωres p g).truncMap h).arrow) (by
      rw [TrayCoeffs.reindex_toTrunc]
      exact (omega_trunc_sq (permits p) (permits_sn (snBC g)) g.toRingHom (snTwist g) h).symm)

lemma basicC_maps : CMaps (aS p) (aΩb p) (basicC p) where
  cup L := (snBasic p L).arrow.cdga.cup
  res {L K} h g := TrayCoeffs.Arrow.cx_square
    (v := ((snBasic p K).reindex (snBC g)).arrow) (by
      rw [snBasic_reindex]
      exact (omega_sq _ _ g.toRingHom (snTwist g) h).symm)

abbrev ΩSeries := (Ωbc p).rg
abbrev ωAct := (aΩb p).rg

abbrev snTruncate := (truncC p).rg
abbrev snBasicMap : (SSeries p).Map (ΩSeries p) := (basicC p).rg

set_option maxHeartbeats 4000000 in
lemma trunc_preserves : Preserves (logAct p) (ωAct p) (snTruncate p) := by
  have h₀ := (truncC_maps p).preserves
  constructor
  · intro L K h g
    have e : (logAct p).res h g = (aΩ p).rg.res h g := (snTwist g).dr_eq
    exact (congrArg (fun u => ((snTruncate p K).whisker (snBC g).op).comp u) e).trans
      (h₀.res h g)
  · intro L X
    have e : ((logAct p).cup L).app X = ((aΩ p).rg.cup L).app X :=
      congrArg (fun q => q.app X) (DiffSpace.cup_eval (spaces (snF p)))
    change (((logAct p).cup L).app X).Maps _ _ _ _
    rw [e]
    exact h₀.cup L X

lemma basic_preserves : Preserves (sAct p) (ωAct p) (snBasicMap p) :=
  (basicC_maps p).preserves

private lemma rg_toTrunc_cut {J : Type*} [Category* J] {S : Sites J}
    (T : TrayCoeffs S) (L : ℕ) :
    ((T.toTrunc L).cdga.cxHom.arrow.rg).comp ((T.cdga.cx.cut L).ι.rg) = 0 := by
  rw [Coeffs.Hom.rg_arrow, ← Coeffs.Hom.rg_comp, TrayCoeffs.toTrunc_cut, Coeffs.Hom.rg_zero]

set_option maxHeartbeats 4000000 in
lemma snTruncate_zero (L : ℕ) :
    (snTruncate p L).comp (Geo.Loginc (Qpbar p) L) = 0 := by
  have e : Geo.Loginc (Qpbar p) L = ((coeffs (snF p)).cut L).ι.rg :=
    (DiffSpace.formDegree (L : ℤ)).ι.hyper_eval (spaces (snF p))
  exact (congrArg (fun u => (snTruncate p L).comp u) e).trans (rg_toTrunc_cut (snOmega p) L)

lemma snBasic_qiso [Tray.Poincare.{0}] (L : ℕ) : (snBasicMap p L).Qiso := by
  have h : (snBasic p L).FQ :=
    (permits p).basic_fq (sn_good p) (Tray.Frame.safe_coe _ _)
  change (snBasic p L).cdga.cxHom.arrow.rg.Qiso
  rw [Coeffs.Hom.rg_arrow]
  exact fun i => (h.qiso i.unop).rg

end OAI.NumberTheory.Transcendence.Deep.Period
