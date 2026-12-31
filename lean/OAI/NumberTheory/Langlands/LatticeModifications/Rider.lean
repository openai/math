module

import OAI.NumberTheory.Langlands.LatticeModifications.ProvincePaint
public import OAI.NumberTheory.Langlands.LatticeModifications.Enlist
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Vital
public import OAI.NumberTheory.Langlands.LatticeModifications.Radiant
public import OAI.NumberTheory.Langlands.LatticeModifications.Emblem
import OAI.NumberTheory.Langlands.LatticeModifications.CrownVault
import OAI.NumberTheory.Langlands.LatticeModifications.Census.Shines.SeatPlate

/-!
# Rider law on a radiant census
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall Campaign Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {c : Census}

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {K : LabelKit} {R : RateAtlas K} {H : Fleet R p}
  {fit : l.Quake → Prop}

private lemma rideHot (hvital : H.Vital.{0} l) (d : Ride H fit)
    {A} (ha : A ⊆ d.mask) (hv) :
    d.r.Hot d.U A ⊤ d.v (d.box.surface A hv) := by
  apply (hvital _ _ (fun i => (d.member i).has) d.v ⊤ (d.station.mono ha) hv).1
  rw [show d.v.width = fun _ => 1 from funext d.width]
  exact tendsto_const_nhds

section

variable {d : Ride H fit}
  {I : Type} [Fintype I] [DecidableEq I]
  {g : Rise l I} {D : Diadem g} {k : Crown D}
  {Z : Finset ℕ} {G : g.Guard d.y Z} {σ : Type}
  (w : g.Wheel σ) (b : k.Scroll G)

private def lodge : d.Lodge Z σ k.B :=
  ⟨k.estate w,k.ledger,G.mix w,b.site⟩

private lemma prepared (rad : c.Radiant) (vital : H.Vital.{0} l)
    (hk : c.accept k) (fits : D.Fits (G.tags d.r.v0)) (existsOk : ∃ A, d.ok Z A) :
    (lodge (d := d) w b).Ready := by
  refine ⟨k.estate_sound w,k.paid,.of_forall ?_⟩
  rintro ⟨X,hx⟩
  let row := k.row X hx
  let u := lodge (d := d) w b
  refine ⟨⟨_,G.watcher _,G.sees _,G.views,k.lamp X _,rfl,rfl,?_,?_⟩⟩
  · have lim : Venue.Limit d.U Z d.r.v d.r.v0 := by
      obtain ⟨A,h⟩ := existsOk
      rw [← h.slots]
      exact (d.station.mono h.sub).v
    intro a
    filter_upwards [rad.raw_eq hk X hx G G.views fits lim a] with j h x
    refine Eq.trans ?_ (h x).symm
    exact congrArg (k.fee X hx a) (b.eq_loc subset_rfl x)
  · intro A ok hv
    have mix : u.estate.L row (u.L.width d.t A) =
        k.price X hx (g.split (G.fresco d.r.s0 d.r.x ⊤ A)) := by
      change k.price X hx (g.split (w (G.mix w (d.t.inks Z A)))) = _
      rw [G.mix_apply]
      refine congrArg _ (congrArg _ (funext fun i => ?_))
      exact (Schedule.dab_chip_top ..).symm
    rw [mix]
    obtain ⟨f,pass,matched⟩ := rad.lens hk X hx G d.r.v0 d.r.s0 d.r.x ⊤ A fits (fun i =>
      (d.station.mono ok.sub).legal _ (ok.slots.symm ▸ G.views.mem i))
    exact ⟨rad.proper hk fits X,f,pass,(rideHot vital d ok.sub hv).vital (G.sees _) matched⟩

end

lemma Census.Radiant.rider (rad : c.Radiant) (vital : H.Vital.{0} l) :
    H.Rider fit (c.emblem l) := by
  intro d Z σ L ho ok
  obtain ⟨I,_,_,g,D,k,G,w,hk,⟨b,rfl⟩,fits⟩ := ho.ok
  exact .of (prepared w b rad vital hk fits ok)

end OAI.NumberTheory.Langlands.LatticeModifications
