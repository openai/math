module

public import OAI.NumberTheory.Transcendence.Geo.SA.BettiPull
public import OAI.NumberTheory.Transcendence.Geo.SA.EffPolynomial
public import OAI.NumberTheory.Transcendence.Geo.An.QLine

/-! # Betti evaluation at probes -/

public section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Effective

open Betti

@[effect] lemma family_qLine [ESABase] :
    Can (ECODE T, SAINPUT f : T → ℂ, baseFamily (fun t => Sp.qLine (f t))) := by
  unfold baseFamily
  simp only [Sp.qLine_apply, Sp.toRingHom_pt, Polynomial.coe_eval₂RingHom]
  esa_eff

@[effect] lemma exact_qLine [AnSA] :
    Can (ALL z : ℂ, esaC z ⟶ₑ baseExact (Sp.qLine z)) := by
  eff_intro' z p
  eff_apply AnCore.toExact
  rw [Sp.qLine_apply, Sp.toRingHom_pt, Polynomial.coe_eval₂RingHom]
  esa_eff

namespace BettiEff

@[effect] lemma evB [ESABase] :
    Can (BAt R s, ALL (X : Cell (SchFT R)) [CellRep X], BSpace T,
      ALL (e : C(T,(Sp R).pt ℂ)) (t : T) (h : e t = s), esaC t ⟶ₑ
      BRing B, INPUT i, getE (X.evB B i e t h)) := by
  eff_intro' R s X T e t h B i
  eff_apply natS _ (SFT.anFunctor s) (SFT.anProbe e) X B
    (Functor.whiskerLeft (SFT.anOver _) (SpaceOver.ev e t h)) i
  · eff_intro j
    eff_change esa (fun x : (X.X j).pt s => (x.val, t))
    esa_eff
  · eff

end BettiEff
end OAI.NumberTheory.Transcendence.Effective
