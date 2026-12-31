module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.GearUp
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.Cafe
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Hotel
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Engine
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Invoice

/-!
# Reaching Age via excursions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Lander
open Supply Vacuum Filter Emission Costume Kiln
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script}
  {P : Plate l E s} {q : Fuel}
  {I : Type} {U : UFrame I}
open Dust
variable {T : Theme I} {x : Yearly E T} {v : ∀ i, (x i).View}
  {m : T.Records} {f h g : Face} {r : I → Schedule S.clock}
  {c : Cruise P x v m y} {t : Terrain l y} {B : ℝ} {R : Tray} {tray : I → Tray}

variable {d : Deck U} {A : T.Patch}

private structure Forecast (U : UFrame I) (R : Tray) (g : Face)
    (x : Yearly E T) (v : ∀ i, (x i).View) (m : T.Records)
    (d : ℕ) (r : I → RateCard) (T : Tune) (u : Volume) : Prop where
  oracle : Oracle U (R.shelf g) T r (counter x v) (pages x m) u
  ashes : Fire.Ashes U (R.shelf g) d r (counter x v) (fun i => (pages x m i).b)

private lemma outlook [Flue]
    (o : Hotel P q) (src : ∀ i, (x i).Ready) (belt : ∀ i, ShopFloor (x i) (v i))
    (z : LaneRace U m h R tray)
    (j : c.Excursion q U R.badges f h r B t)
    {D u s' T}
    (rtn : Return c U R g q.d s' D u)
    (good : Kiln.Good D T) :
    Forecast U R g x v m q.d s' T u := by
  have b := j.baked z o src (fun i => (belt i).market) rtn
  refine ⟨good b, Flue.ashes (s := c.stove) ?_ rtn.toast.ashes⟩
  refine ⟨b.burns, fun u v => rtn.prices _ u _ v,
    .of_forall (fun i => (belt i).rings), ?_, j.gap o rtn⟩
  exact (j.burns z o src (fun i => (belt i).market) g).mono
    fun _ ⟨_,s,h⟩ => ⟨s,fun {A} => h A⟩

private lemma Album_cont (V : Album) : Continuous (V.total g) := by
  refine continuous_finsetProd _ fun j _ => (V.continuous j).comp
    (continuous_const.prodMk (continuous_pi fun c => ?_))
  change Continuous (fun a : Col → ℝ => if c.1 = j then a c else 0)
  split_ifs <;> fun_prop

private lemma forecast [SprintKit] [Thermostat] [Flue]
    (o : Hotel P q) (src : ∀ i, (x i).Ready) (belt : ∀ i, ShopFloor (x i) (v i))
    (u : d.Under h) (ok : A.OK d m)
    (fuel : Refuels P q x v d m h r) (n : g.Nonempty) (cov : d.Covers g) :
    ∃ (V : Album) (θ : I → V.Θ) (T : Tune),
      Ripe V g ∧ Tendsto θ U.f (𝓝 V.center) ∧
      ∀ᶠ i in U.f, Forecast (d.epoch.inn i) (d.tray i) g x v m q.d (fares q r d.tray)
        T (V.vol (θ i)) := by
  obtain ⟨B,b,f,y,t,k,fit,e⟩ := fuel
  have s : g ⊆ h := by
    obtain ⟨j,jd⟩ := u.nonempty
    exact (cov _ jd).trans (u.sub _ jd)
  obtain ⟨L,D,W,near,hosts,ripe⟩ := o.cache fit n (s.trans k)
  let V := cacheBook W B
  have sweet : Ripe V g := by
    intro τ w hw i hi
    exact div_pos (ripe τ.1 _ hw _ hi)
      (lt_of_lt_of_le (by positivity) (τ.2 i).property.1)
  have : Nonempty V.Θ := ⟨V.center⟩
  obtain ⟨T,good⟩ := Thermostat.good (temper D (B:=envelope h B) envelope_pos)
  suffices ∀ᶠ i in U.f, ∃ z, Forecast (d.epoch.inn i) (d.tray i) g x v m q.d
      (fares q r d.tray) T (V.vol z) by
    obtain ⟨θ,a⟩ := U.eventually_exists.mp this
    exact ⟨{ V with center := (U.ultra.map θ).lim }, θ,T,sweet,(U.ultra.map θ).le_nhds_lim,a⟩
  filter_upwards [e L near,u.valid.race,u.race_on,d.epoch.eventually_iff.mp (ok.sound u.valid),
    d.epoch.eventually_iff.mp ok.tray] with i go age on sound tray
  have z : LaneRace (d.epoch.inn i) m h (d.tray i) d.tray :=
    ⟨on.1,age,u.race_face i,sound,tray⟩
  obtain ⟨t,l,c,j⟩ := go
  obtain ⟨z',rtn⟩ := hosts.back o.pos z k j l b
  exact ⟨z',outlook o src belt z j rtn good⟩

theorem Hotel.cafe [SprintKit] [GearUpKit] [ShopFloorKit]
    [Thermostat] [Flue] [ChartKit] (o : Hotel P q) (docks : P.Docks) :
    P.Cafe q := by
  refine ⟨docks, ?_⟩
  intro I T U x v A d m h g r src u fuel ok re n cov
  have belt := fun i => ShopFloorKit.floor o.costumer (src i) (v i)
  obtain ⟨V,θ,T,sweet,l,k⟩ := forecast o src belt u ok re n cov
  have sound := ok.sound u.valid
  refine ⟨V.total g, {
    kit := ok.tray.mono fun _ e => congrArg Tray.kit e.symm
    grade := ?_
    flat := ?_
    scale := (card_match_unit fuel ok).mono fun _ h _ _ _ s => (h _ s).symm
    ready := ?_
    cinders := ?_
    yawning := sound.mono fun i => GearUpKit.yawns o.costumer (src i) _ _ },
    fun _ hw => Finset.prod_pos (sweet _ _ hw)⟩
  · refine (ok.tray.and sound).mono fun i ⟨e,s⟩ => ?_
    rw [Deck.kit, ← e]
    exact (Book.grade_spec (ChartKit.weaveBook s.names ((src i).valid _ s).signed)).2
  · refine (ok.tray.and sound).mono fun i ⟨e,s⟩ => ?_
    rw [← e]
    exact (src i).flat _ s
  · rw [cost_counter]
    refine ⟨u.valid,u.nonempty,cov,Album_cont V,?_,
      V,θ,T,fun _ _ _ => rfl,l,k.mono (fun _ => Forecast.oracle)⟩
    refine (ok.tray.and sound).mono fun i ⟨e,s⟩ => ?_
    rw [← e]
    have z := (src i).valid _ s
    exact ⟨(belt i).workshop,z.signed,
      chart_light o.costumer (src i).toStaffed s.names,z.separates,z.signed_sep⟩
  · rw [Years.Cinders,cost_counter]
    exact k.mono (fun _ => Forecast.ashes)

lemma Plate.Cafe.ignitor [MorningLaw] [GearUpKit]
    (c : P.Cafe q) (on : E.On) : P.Ignitor q := by
  constructor
  intro I T U x v A d m h g r src u fuel ok re n cov
  obtain ⟨_,w,_⟩ := c.breakfast src u fuel ok re n cov
  exact MorningLaw.age w (GearUpKit.equipped on src v U) n
    ⟨u.valid,u.nonempty,cov,ok.tray⟩ (ok.sound u.valid)

end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
