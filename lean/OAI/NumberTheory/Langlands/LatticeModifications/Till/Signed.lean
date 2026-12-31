module

public import OAI.NumberTheory.Langlands.LatticeModifications.Till.Showcase.ShowcaseGeneration
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Leg
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Signatures determine compensation
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Till

open CategoryTheory Limits DG Collapse Lab

variable {σ : Type} {L : Lab σ} {d : Direction L} {M : Lab d.desk.ι}
    {T : Till d} {V : Venue M} {F : V.C ⟶ T.home.C}
    {dim} {s : d.desk.Script} {x : V.C.Obj → ℂ}

theorem Valid.ink (t : T.Valid dim) (hs : d.desk.Sound s)
    {e a} (ha : (e,a) ∈ s) {n : ℕ} (hn : 0 < n) :
    T.home.Ink (T.mark (n • e)) (Venue.symbol a) (T.register.pay s) := by
  intro X k
  apply t.register.pay_piece hs ha
  refine ⟨n+n, by omega, ?_⟩
  obtain ⟨i,b⟩ := t.law.add (n • e) (n • e) X
  rw [add_smul, ← cancel_mono i.hom,b,k,zero_comp]

theorem Ready.staffed (t : T.Ready dim) : T.home.Staffed := Venue.staffed t.bench

theorem Showcase.enters (h : T.Showcase V F) :
    (Route.id _).Enters M d.cone :=
  .of_maps h.includeTube

theorem Showcase.license (h : T.Showcase V F) (t : T.Ready dim) :
    T.home.License M (.id _) :=
  t.staffed.license h.enters.toSafe

theorem Signed.eq [Price.InitialAPI] (i : T.Signed V F s x)
    (t : T.Valid dim) (h : T.Showcase V F)
    (hs : d.desk.Sound s)
    (hx : IsCharge (C := V.C.triCat) x) :
    x = F.collect 1 (T.register.pay s) := by
  have hy := (t.register.charge_pay hs).collect F 1
  funext X
  refine h.by_pieces t.toReady hs
    (fun X => x X = F.collect 1 (T.register.pay s) X) ?_ ?_ ?_ X
  · exact fun _ z => (hx.isZero z).trans (hy.isZero z).symm
  · intro _ _ _ a b c
    rw [hx c,hy c,a,b]
  · intro e a w n hn
    obtain ⟨m,b,k⟩ := i _ _ w n hn
    have y : V.Sign m (Venue.symbol a) (F.collect 1 (T.register.pay s)) :=
      h.leg.sign h.staffed (h.license t.toReady) b
        (by rw [Venue.promote_id]; exact (t.ink hs w hn).sign)
    exact ⟨m,b,fun X z => (k X z).trans (y X z).symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Till
