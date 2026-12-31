module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk.Circus
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Krill
public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Moon

/-!
Abstract T1 chamber kernel.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk
open Peak PIT Supply Lab Wall

variable {r : Roster} {S : Shape r}
  {I : Type} {B : Machine I} {x y : Pod S B} {v : Arena S B}
  [Serre.Available.{0}] {H : Heart} {K : Type}
  {w : Kiosk B} {L : Lamps B} {P : v.Envelope L}

theorem credit [KrillLaw]
    (basic_left : x.edict.Basic)
    (good_left : x.test.Good)
    (basic_right : y.edict.Basic)
    (good_right : y.test.Good)
    (basic : P.edict.Basic)
    (rises : P.edict.Rise)
    (rich : ∃ n, (v.test P.bids).Rich n)
    (passage : (Tiny.passage P).Valid P.edict)
    (reads : (Tiny.passage P).Reads P.reader P.edict.st v.head)
    (checks : P.reader.Checks P.edict)
    (polish : P.Polish)
    (fil : ∀ᶠ i in v.wheel.U.f, (L i).FilteredBy (w.viewer.lamp i)) :
    w.Credit (x := x) (y := y) P.bids (Tiny.passage P) P.reader := by
  let lamps : Lamps v.machine := fun y => w.viewer.lamp y.2
  have f : (Tiny.passage P).Filters P.edict.st v.head lamps :=
    KrillLaw.spectrum _ _ _ lamps le_rfl basic.heading rfl polish
      ((v.turret.snd v.wheel.U).eventually fil)
  exact ⟨basic_left,good_left,basic_right,good_right,basic,rises,rich,
    passage,reads,checks,f.kill reads⟩

lemma enroll [MintLaw] [KioskLaw]
    {p : Duo x y v} {b : Bourse x y H K} {a : v.Bids} {E : High v} {R : Crown v} {z : Stamp B}
    (links : p.Links a)
    (ready : w.Ready p)
    (sib : w.Sibling (v := v) z)
    (credit : w.Credit (x := x) (y := y) a E R)
    (valid : b.Valid p E R) :
    w.Enrolled p E R b := by
  obtain ⟨_, g⟩ := MintLaw.rich H
  exact ⟨ready,valid,⟨z,sib⟩,⟨_,links,credit⟩,
    (KioskLaw.goal links ready sib credit g.toGood valid).1,
    fun _ g => (KioskLaw.goal links ready sib credit g valid).2.1⟩

open DG

theorem activate [Probe.PricingAPI] [Tiny.Kit] [KioskLaw]
    {b : Bourse x y H K} {q : Award x y} {p : Duo x y v}
    {z : Stamp B} {sat : ℚ} {D : Duplex L x.P.Yaw} {f : Hear (cpx w.Seed)}
    (links : p.Links P.bids)
    (ready : w.Ready p)
    (sib : w.Sibling (v := v) z)
    (cc : Tiny.ClearCase w x y z sat)
    (credit : w.Credit (x := x) (y := y) P.bids (Tiny.passage P) P.reader)
    (valid : b.Valid p (Tiny.passage P) P.reader)
    (award : q.Ready p)
    (guarantee : Guaranteed links q)
    (moon : Tiny.Moon p D P q)
    (sun : ∀ X inp, Peak.Realizes f X inp →
      Tiny.Sunrise x w ((Tiny.office x v D).reader x.wharf.st.U) inp X) :
    w.Payroll p b q sat f := by
  refine ⟨award, fun _ g _ _ r => (KioskLaw.goal links ready sib credit g valid).2.2
    q award _ _ _ ?_⟩
  exact Tiny.Kit.cash links moon.space moon.awards award.pos moon.fuel
    guarantee ready sib cc credit (sun _ _ r)

end OAI.NumberTheory.Langlands.LatticeModifications.Rees.Kiosk
