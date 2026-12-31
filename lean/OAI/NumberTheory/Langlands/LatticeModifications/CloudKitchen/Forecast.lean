module

public import OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen.Cart
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Engine
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.GearUp

/-!
# Forecast for d+1

Parallel to `../Lander/Kettle`, but equipped with an oven and stopping
before converting the dial to a tune.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen

open Supply Vacuum Filter Costume Kiln Lander
open scoped Ac _root_.Topology

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script}
  {P : Plate l E s} {q : Fuel}
  {I : Type} {U : UFrame I}

open Emission Dust

variable {T : Theme I} {x : Yearly E T} {v : ∀ i, (x i).View}
  {m : T.Records} {f h g : Face} {r : I → Schedule S.clock}
  {c : Cruise P x v m y} {t : Terrain l y} {B : ℝ} {R : Tray} {tray : I → Tray}
  {d : Deck U} {A : T.Patch}

/-- Forecast at one tray/inner epoch. -/
structure Aye (P : Plate l E s) (U : UFrame I) (R : Tray) (g : Face)
    (x : Yearly E T) (v : ∀ i, (x i).View) (m : T.Records)
    (d : ℕ) (r : I → RateCard) (D : Dial) (u : Volume) : Prop where
  prices : R.Prices U r
  ashes : Fire.Ashes U (R.shelf g) d r (counter x v) (fun i => (pages x m i).b)
  cooked : ∃ y, ∃ c : Cruise P x v m y,
    Baked U (R.shelf g) D r c.stove u ∧
    Strings.Oven (c.flat U) (R.shelf g) D (fun w => r w.1)
      (fun i => (P.win.locker (c.width i)).gear)
      (fun i => (P.actor.chart (c.record i)).book) u

private lemma outlook [Flue]
    (o : Hotel P q) (src : ∀ i, (x i).Ready) (belt : ∀ i, ShopFloor (x i) (v i))
    (z : LaneRace U m h R tray)
    (j : c.Excursion q U R.badges f h r B t)
    {D u s'}
    (rtn : Cart c U R g q.d s' D u) :
    Aye P U R g x v m q.d s' D u := by
  have b := j.baked z o src (fun i => (belt i).market) rtn.toReturn
  refine ⟨rtn.prices,Flue.ashes (s := c.stove) ?_ rtn.toast.ashes,y,c,b,rtn.oven⟩
  refine ⟨b.burns, fun u v => rtn.prices _ u _ v,
    .of_forall (fun i => (belt i).rings), ?_, j.gap o rtn.toReturn⟩
  exact (j.burns z o src (fun i => (belt i).market) g).mono
    fun _ ⟨_,s,h⟩ => ⟨s,fun {A} => h A⟩

theorem Kitchen.forecast [SprintKit] [ShopFloorKit] [Flue]
    (o : Kitchen P q) (src : ∀ i, (x i).Ready)
    (u : d.Under h) (ok : A.OK d m)
    (fuel : Refuels P q x v d m h r) (cov : d.Covers g) :
    ∃ (V : Album) (θ : I → V.Θ) (D : Dial), D.size = q.d+1 ∧
      Ripe V g ∧ Tendsto θ U.f (𝓝 V.center) ∧
      ∀ᶠ i in U.f, Aye P (d.epoch.inn i) (d.tray i) g x v m q.d (fares q r d.tray)
        D (V.vol (θ i)) := by
  obtain ⟨B,b,f,y,t,k,fit,e⟩ := fuel
  have s : g ⊆ h :=
    let ⟨j,jd⟩ := u.nonempty
    (cov _ jd).trans (u.sub _ jd)
  obtain ⟨L,D,W,near,hosts,ripe,size⟩ := o.cache fit (s.trans k)
  let V := cacheBook W B
  let D' := temper D (B:=envelope h B) envelope_pos
  have sweet : Ripe V g := by
    intro τ w hw i hi
    exact div_pos (ripe τ.1 _ hw _ hi)
      (lt_of_lt_of_le (by positivity) (τ.2 i).property.1)
  have : Nonempty V.Θ := ⟨V.center⟩
  suffices ∀ᶠ i in U.f, ∃ z, Aye P (d.epoch.inn i) (d.tray i) g x v m q.d
      (fares q r d.tray) D' (V.vol z) by
    obtain ⟨θ,a⟩ := U.eventually_exists.mp this
    exact ⟨{ V with center := (U.ultra.map θ).lim }, θ,D',size,sweet,(U.ultra.map θ).le_nhds_lim,a⟩
  filter_upwards [e L near,u.valid.race,u.race_on,d.epoch.eventually_iff.mp (ok.sound u.valid),
    d.epoch.eventually_iff.mp ok.tray] with i go age on sound tray
  have z : LaneRace (d.epoch.inn i) m h (d.tray i) d.tray :=
    ⟨on.1,age,u.race_face i,sound,tray⟩
  obtain ⟨t,l,c,j⟩ := go
  obtain ⟨z',rtn⟩ := hosts.back o.pos z k j l b
  exact ⟨z',outlook o.hotel src (fun i => ShopFloorKit.floor o.costumer (src i) _) z j rtn⟩

end OAI.NumberTheory.Langlands.LatticeModifications.CloudKitchen
