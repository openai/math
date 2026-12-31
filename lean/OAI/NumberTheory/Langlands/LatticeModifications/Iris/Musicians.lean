module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Orchestra
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Spring
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Matinee
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Tuning
import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial.Complete
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.WarmYear

/-!
# Activating warranties
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

section


open PIT Ministry Worth Custodian Supply Filter

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L} {r : PIT.Station I}
  {Q : Floor r h e}

private lemma depths_one {a : Airspace s} (ha : a.Valid) :
    a.fan.depths 1 = fun _ => (s.q.arr false).boxSpeed p s.w := by
  funext _ v
  rw [← ha.speed]
  change _ * (1 / _) = _
  rw [mul_one_div]

private lemma mild (g : Gates r) : Pillar.Mild r where
  pad := zero_le_one.trans g.pad.le
  lax := by
    intro A B e
    rw [g.trim]
    exact fun b => b.mono e
  union := by
    rw [g.trim]
    exact fun _ _ a b => a.union b

variable [PeriodKit] [Pillar.SpringKit]

private theorem dry {allows} (v : Q.Vetted allows) : Dry Q allows := by
  intro d P a
  obtain ⟨u,p⟩ := v.warehouses d P a
  refine ⟨u,p,?_⟩
  exact Pillar.SpringKit.squeezed
    (p.good.warm v.operating.basic.deep)
    (.of_forall fun i => ((v.operating.wingAboard d).full i).toGood)
    (mild (v.operating.gates.wing_gates _))
    p.honest.mix
    (PeriodKit.sound p.good).promotes

end

open Supply Worth Ministry Lander Mandate Author
open scoped Ac
open PIT Custodian

private theorem tuned_year
    {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {P : Site l y} {I : Type} {U : UFrame I}
    {A : Ac.{0}} [Tensor A] {E : Costumer A} {s : Script} {T : Plate l E s}
    [GenericKit.{0}] {L : LabelKit} {R : RateAtlas L}
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox R p C} {x : Tape T D} {b : Album x U}
    {a : Year b P} (k : a.Live)
    (civil : T.win.Civil) (clear : T.win.Clear) :
    Instruments a.cab.U a.cab.h a.cab.W := by
  obtain ⟨_, c, _⟩ := k.clear
  exact tuned k.ci b.run a.m c.booked.pos (fun _ => rfl) c.booked.deep
    (fun _ => civil) (fun _ => clear)

theorem musicians
    [PrintingKit] [PeriodKit] [Pillar.SpringKit] [RecoveryKit]
    [Swan.Kit] [OpenWater] [Visibility] : Orchestra where
  play {K _ _ S p l y P I U A _ E s T _ L R C _ _ _ _ D x b} _ _ a R' {_ _} q
      bay civil clear live ap display unary vetted st bank aura detector := by
    let : (Clerk.room a.cab.wheel a.cab.paid.lamp).U.CI := live.ci
    have goods := bay.goods R'
    have e := vetted.operating.basic.eagle
    refine matinee live.good ap (tuned_year live civil clear) vetted (dry vetted) st
      bank aura (goods.cone display e) detector ?_
    have pg := goods.pledge true a.stay unary display.ready e.air
    unfold Bay.shore at pg
    rw [depths_one e.air] at pg
    exact ⟨goods.beats display e.air,pg⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Iris
