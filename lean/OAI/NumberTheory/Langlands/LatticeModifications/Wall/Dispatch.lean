module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Delivery
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Sealing
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Detect

/-!
# Badge compatibility with leased action
-/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG AG.Space


open Shape _root_.OAI.NumberTheory.Langlands.Witt

variable {R : Roster} {S : Shape R} {A : R.Alg} [PerfectRing A R.p]
    {Y : Space R.k} {f : Y ⟶ S.poles} {t m l : ℕ∞}

namespace Shape
open Pilot Race isoJet

lemma signal_top_token (r : S.Race A) (l) (i : R.I) :
    signal l r.pilot i = ofGauge l (latSpace.std _ _ _ _) (ghostGauge.rat (Actor.close i (token ⊤ r))) := by
  change (isoJet ..).map (core.proj ..) (wjet _ (r.pilot i)) =
    ofGauge _ _ (ghostGauge.pt (Gauge.map (algebraMap (Laurent R.p A) _)
      (Gauge.map (R.jetRat A) (Gauge.map JetRing.of (r.pilot i)))))
  rw [map_wjet, wjet, ← Lats.pt_std, ofGauge_pt]
  exact congrArg (fun z => isoJet.pt (k:=R.k) l (Lats.std _ _ _ A)
    (Gauge.map z (r.pilot i))) (show
      (algebraMap _ _).comp (WittVector.map (core.proj R.p A).hom.toRingHom) =
        (algebraMap (Laurent R.p A) _).comp ((R.jetRat A).comp JetRing.of) from by
    rw [Ground.jetRat,← show (R.unjet A).comp JetRing.of =
        WittVector.map (core.proj R.p A).hom.toRingHom from RingHom.ext R.unjet_of,
      IsScalarTower.algebraMap_eq _ (Laurent R.p A) _]
    rfl)

lemma bell_of_actor (h : S.Fits m l) (a : (S.gd l).arr A)
    (b : S.Actor ⊤ A) (hb : b.Fits 0) (e : Actor.lower le_top b = a.actor) (i : R.I) :
    (S.bell m).app ((S.runMap h).arr.app a) i =
      ofGauge (S.throttle m) (latSpace.std _ _ _ _) (ghostGauge.rat (Actor.close i b)) := by
  obtain ⟨r,rfl⟩ := token_surj (by simp) b hb
  rw [lower_token] at e
  rw [run_bell,ring_eq h a r e,signal_top_token]

omit [PerfectRing A R.p] in
private lemma cast_full (j : isoJet R.p R.k R.n R.E ⊤ A)
    {k : isoJet R.p R.k R.n R.E m A} {M g} (e : k = ofGauge m M g) (c) :
    (fullGauge ..).app (castAfter j k c) =
      g * (fullGauge ..).app j := by
  subst k
  obtain ⟨N,h,rfl⟩ : ∃ N h, ofGauge ⊤ N h = j := ⟨_,_,ofGauge_fullGauge _⟩
  rw [castAfter_ofGauge,fullGauge_ofGauge,fullGauge_ofGauge]

end Shape

namespace Badge

lemma Seals.read {b : Badge S A} {d : S.lease ⊤ S.fits_max f A}
    (t : b.Seals d) (i : R.I) :
    ((isoJet.fullGauge ..).app ((S.ensign _ _ _ i).app d.val.1))⁻¹ =
      ghostGauge.rat (b.g i) := by
  change (uBranch.fullMarker ..).app (d.val.1.val.1.1 i) = _
  rw [← t.slip, slip_top]; exact Shape.Mark.marker_ticket _

omit [PerfectRing A R.p] in
lemma top_low (b : Badge S A) : b.low ⊤ = b.data := forget_refl _

private lemma act_top {b : Badge S A} {d : S.lease ⊤ S.fits_max f A}
    (w : b.Seals d) (s : S.Safe ⊤ ⊤ f) (a : S.Actor ⊤ A) (ha : a.Fits 0) :
    (b.act a ha).Seals
      ((S.deliver S.fits_max s).act (b.arrow a ha ⊤) d w.low) := by
  set d' := (S.deliver S.fits_max s).act (b.arrow a ha ⊤) d w.low
  obtain ⟨c,w'⟩ := exists_seal_top d'
  suffices b.act a ha = c from this.symm ▸ w'
  apply Badge.ext
  · rw [← top_low, ← top_low c, w'.low, ← tgt_arrow]; rfl
  funext i
  apply ghostGauge.rat_injective
  rw [act_g,map_mul,map_inv,← w.read, ← w'.read]
  have j := bell_of_actor S.fits_max (b.arrow a ha ⊤) a ha rfl i
  have k := (S.runMap S.fits_max).src (b.arrow a ha ⊤)
  replace k : (S.traffic ⊤).src.app ((S.runMap S.fits_max).arr.app (b.arrow a ha ⊤)) =
      (S.shore ⊤ ⊤ f).app d.val.1 :=
    k.trans ((congrArg _ w.low).trans d.property.symm)
  change _ = ((isoJet.fullGauge ..).app ((S.ensign _ _ _ i).app ((S.portSail s).act _ _ k)))⁻¹
  rw [ensign_portSail,cast_full _ j,mul_inv_rev]

omit [PerfectRing A R.p] in
lemma forget_arrow (b : Badge S A) (a : S.Actor ⊤ A) (ha : a.Fits 0) {k : ℕ∞} (h : l ≤ k) :
    (S.forgetMap h).arr.app (b.arrow a ha k) = b.arrow a ha l :=
  Reframe.Arrow.ext (b.forget_low h) (Actor.lower_lower ..)

lemma Seals.act {h : S.Fits m l} {b : Badge S A} {d : S.lease t h f A}
    (w : b.Seals d) (s : S.Safe t m f) (a : S.Actor ⊤ A) (ha : a.Fits 0) :
    (b.act a ha).Seals ((S.deliver h s).act (b.arrow a ha l) d w.low) := by
  have s' : S.Safe ⊤ ⊤ f := ⟨_,PortRange.top,s.choose_spec.2⟩
  let j := S.leaseMap h S.fits_max le_top le_top le_top (𝟙 _) (Category.id_comp f)
    (t := t) (t' := ⊤)
  obtain ⟨d',w',rfl⟩ : ∃ d', b.Seals d' ∧ j.app d' = d :=
    let d' := b.stamper ⊤ S.fits_max _ w.pole
    have w' : b.Seals d' := seals_stamper ..
    ⟨d',w',(w'.lower ..).ext w rfl⟩
  have e := deliver_leaseMap h S.fits_max s s' le_top le_top le_top (𝟙 _) (Category.id_comp f)
  convert (act_top w' s' a ha).lower le_top le_top le_top (𝟙 _) (Category.id_comp f) using 1
  exact ((e.act _ _ _).trans ((S.deliver h s).act_congr (forget_arrow ..) rfl)).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge
