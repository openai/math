module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Reception
public import OAI.NumberTheory.Langlands.LatticeModifications.Palm.GrantFee
public import OAI.NumberTheory.Langlands.LatticeModifications.CenterWarp

/-! # Wrappers for reception -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open Lab Wall AG AG.Space
open Supply PIT Emission XP
open scoped Ac

-- Angle stamps are dependent functions.
set_option backward.isDefEq.lazyProjDelta false


variable {R : Wall.Roster} {S : Wall.Shape R} {j : S.Flare}
  {A : Ordnance S} {F : Face} {d : Wall.Dial S F}
  {k : j.Seal A.D}
  {N : Set A.D.Stone}
  [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {a : ℚ} {m : T.Records}
  {c : Seal.Mode}
  {p : (A.alcove d).Bounty (x.venue U c F m)}

omit [Serre.Available] in
theorem resonant (w : j.seer.Warp j.m j.form j.scale) :
    Resonant j d := by
  intro l hl P u g y h
  have e := w.trace l d.width u hl P g y h
  rw [Regalia.width, Regalia.writer_apply]
  erw [e,MvPolynomial.eval_C, Complex.ofReal_ratCast]

theorem indemnity [SealLaw] [BookLaw]
    {t : Narrow x} {z : Seal.Mode} {tar : Tariff}
    (hg : Palm.Grant c p (t.gadget U F a m z) tar (Palm.fares A d j.toBrocade k N)) :
    Indemnity j k a p N t := by
  intro l _ s r fee win
  exact ⟨z, hg.trace s j.seer l r fee (fun n => (win n).win)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
