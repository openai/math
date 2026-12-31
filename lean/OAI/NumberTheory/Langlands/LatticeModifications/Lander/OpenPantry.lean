module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Register
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Drawer
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Reception
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.GearUp
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Cache
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Invoice

/-!
# Extracting exact volume in heater transfer

Parallel to the positivity transfer proof in `Kettle`, exposing
the heated album center.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lander

open CategoryTheory.Langlands

open Supply Vacuum Filter Costume Emission
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script}
  {I J : Type} {U : UFrame I} {V : UFrame J}

open Kiln Dust

variable {P : Plate l E s} {q : Fuel}

private lemma ForecastVolume.live {f g : Face} {t : Terrain l y} {vol} {u}
    (a : ForecastVolume t f g u vol) (pos : 0 < u) (fit : Terrain.Fits f t) (s : g ⊆ f)
    (z) (w : g.White z) : 0 < vol (fun i => z i) := by
  rw [a.predicts]
  · exact Finset.prod_pos fun j hj => div_pos (volume_white fit.legal s z w j hj) pos
  · intro i hi
    dsimp
    rw [w.supports _ hi, Rat.cast_zero]

section

variable [SprintKit] [Thermostat]
  {T : Theme I} {x : Yearly E T} {v : ∀ i, (x i).View}
  {d : Deck U} {A : T.Patch} {m : T.Records} {f g : Face}
  {r : I → Schedule S.clock} {u : ℝ}
  {t : J → Terrain l y} {t' : Terrain l y}
  {b : U.Branch V}

private lemma drawer (o : Pantry P q)
    (src : ∀ i, (x i).Ready) (belt : ∀ i, ShopFloor (x i) (v i))
    (h : d.Under f) (ok : A.OK d m)
    (slice : Cruise.Boarding.Sliced P x v m d t f q r u b)
    (brief : Schedule.Briefing r b (fun j => (t j).sched) f u)
    (fit : Terrain.Fits f t') (cl : Terrain.Climate V f t t')
    (rows : Terrain.Season.After f b t d.epoch)
    (face : Face) :
    ∃ (W : Album) (θ : I → W.Θ) (τ : Tune),
      W.vol W.center = net (fun _ => u) (t'.volume f) ∧
      Tendsto θ U.f (𝓝 W.center) ∧
      ∀ᶠ i in U.f, Oracle (d.epoch.inn i) ((d.tray i).shelf face) τ (fares q r d.tray)
        (counter x v) (pages x m) (W.vol (θ i)) := by
  obtain ⟨B,b₁,b₂⟩ : ∃ B, u < B ∧ u⁻¹ < B := exists_gt (max u u⁻¹) |>.imp
    fun _ => max_lt_iff.mp
  have lo : B⁻¹ < u := by simpa using one_div_lt_one_div_of_lt (inv_pos.mpr brief.pos) b₂
  obtain ⟨z,tz,slices⟩ := slice B ⟨lo, b₁⟩
  obtain ⟨L,D,W,near,hosts⟩ := o.pick fit
  let w := cacheBook W B
  have : Nonempty w.Θ := ⟨w.center⟩
  obtain ⟨τ,good⟩ := Thermostat.good (temper D (B := envelope f B) envelope_pos)
  suffices ∀ᶠ i in U.f, ∃ a,
      (∃ t', Terrain.Climate (b.after (d.epoch.inn i)) f t t' ∧
        w.vol a = net (fun _ => z i) (t'.volume f)) ∧
      Oracle (d.epoch.inn i) ((d.tray i).shelf face) τ (fares q r d.tray)
        (counter x v) (pages x m) (w.vol a) by
    obtain ⟨θ,g⟩ := U.eventually_exists.mp this
    have tp : Tendsto θ U.f (𝓝 (U.ultra.map θ).lim) := (U.ultra.map θ).le_nhds_lim
    exact ⟨{w with center := (U.ultra.map θ).lim}, θ, τ,
      drawer_center cl brief.pos tz tp (eventually_and.mp g).1, tp, (eventually_and.mp g).2⟩
  filter_upwards [slices, near.after cl rows, h.valid.race, h.race_on,
    d.epoch.eventually_iff.mp (ok.sound h.valid), d.epoch.eventually_iff.mp ok.tray]
    with i slice ⟨s,l,fit,cl⟩ race on sound tray
  obtain ⟨c,j⟩ := slice s fit cl
  have race : LaneRace (d.epoch.inn i) m f (d.tray i) d.tray :=
    ⟨on.1,race,h.race_face i,sound,tray⟩
  obtain ⟨_,e,oracle⟩ := hosts.draw o.toHotel src (fun i => (belt i).market) good race j l
    (brief.pos.trans b₁) face
  exact ⟨_,⟨_,cl,e⟩,oracle⟩

variable [ChartKit] [ShopFloorKit] [VacuumKit]

theorem Pantry.positive (o : Pantry P q)
    (src : ∀ i, (x i).Ready) (h : d.Under f)
    (ok : A.OK d m) (fuel : A.Fueled U q r)
    (slice : Cruise.Boarding.Sliced P x v m d t f q r u b)
    (brief : Schedule.Briefing r b (fun j => (t j).sched) f u)
    (fit : Terrain.Fits f t') (cl : Terrain.Climate V f t t')
    (rows : Terrain.Season.After f b t d.epoch)
    (ne : g.Nonempty) (cov : d.Covers g)
    {vol} (a : ForecastVolume t' f g u vol) :
    Positive U m.kit g m.scale ((x.years v).machine m).book
      (fun i => ((x.years v).lamp m i).cost) vol ∧
      ∀ z, g.White z → 0 < vol (fun i => z i) := by
  have belt := fun i => ShopFloorKit.floor o.costumer (src i) (v i)
  obtain ⟨W,θ,τ,center,l,oracle⟩ := drawer o src belt h ok slice brief fit
    cl rows g
  have sound := ok.sound h.valid
  have sub : g ⊆ f := by
    obtain ⟨j,jd⟩ := h.nonempty
    exact (cov _ jd).trans (h.sub _ jd)
  refine ⟨?_, a.live brief.pos fit sub⟩
  suffices (x.years v).Thermal U m d g (pages x m) (fares q r d.tray) vol from
    this.positive ne
  refine {
    kit := ok.tray.mono fun _ e => congrArg Tray.kit e.symm
    grade := ?_
    flat := ?_
    scale := (card_match_unit fuel ok).mono fun _ h _ _ _ s => (h _ s).symm
    ready := ?_
  }
  · refine (ok.tray.and sound).mono fun i ⟨e,s⟩ => ?_
    rw [Deck.kit, ← e]
    exact (Book.grade_spec (ChartKit.weaveBook s.names ((src i).valid _ s).signed)).2
  · refine (ok.tray.and sound).mono fun i ⟨e,s⟩ => ?_
    rw [← e]
    exact (src i).flat _ s
  · rw [cost_counter]
    have total : ∀ z, 0 ≤ z → g.supports z → W.total g z = vol z := by
      intro z _ supp
      rw [a.predicts supp, Album.total, center]
    refine ⟨h.valid,h.nonempty,cov,a.continuous,?_,W,θ,τ,total,l,oracle⟩
    refine (ok.tray.and sound).mono fun i ⟨e,s⟩ => ?_
    rw [← e]
    have z := (src i).valid _ s
    exact ⟨(belt i).workshop,z.signed,
      chart_light o.costumer (src i).toStaffed s.names,z.separates,z.signed_sep⟩

end

section
variable [SprintKit] [Thermostat] [CableKit] [ChartKit] [ShopFloorKit] [VacuumKit]

private lemma Pantry.register (o : Pantry P q) (docks : P.Docks) :
    P.Register q := by
  constructor
  intro I J U V T x v d A m f g r u y t t' e b k vol
    src h ok fuel ent pass wide brief fits fit cl rows ne cov a
  refine o.positive src h ok fuel ?_ brief fit cl rows ne cov a
  exact fun _ => Cruise.Boarding.slices docks fits wide src h ok ent pass brief

end

open FieldSetup.Scope

variable [GenericKit.{0}] [VelocityKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]

theorem Tape.Stock.pantry [ChartKit] [SprintKit]
    {V : Vocalist R p C} {x : Tape P V.vox} {H : Fleet R p}
    {ω : FrostCode S.clock.totalDim} {Pch : Legend.Patch l} (a : x.Stock H)
    (pos : 0 < S.clock.totalDim) (per : Pch.Perennial)
    (winter : H.Winter Quake.InSeason Pch ω) :
    Pantry P (H.ore S) := by
  refine ⟨a.hotel pos per winter, ?_⟩
  intro y f t fit
  obtain ⟨L,W,n,w,cov,-,v⟩ := cache per fit
  obtain ⟨mN,steam⟩ := winter.steams _ L w cov
  refine ⟨L,ω.dial mN,W,n,v,?_⟩
  intro I U T t e m B tray face g ht
  -- As in the hotel proof, use the actual volume in the winter mission.
  have := g.day.ci
  obtain ⟨s,q⟩ := steam mN le_rfl (B := B.shelf face)
    (m := fun i => (P.actor.chart (m i)).mill) (k := repaired x m tray e)
    ht g.day.fits.inSeason (fun _ => a.member)
    (g.morning a) (g.plugged a)
    (g.day.express pos rfl _)
    (g.fires_guest a.auth.costumer a.auth.ready a.auth.general)
    (.inr (g.wide_gear a.auth.general))
  exact ⟨s,q⟩

variable [SprintKit] [Thermostat] [CableKit] [ChartKit] [ShopFloorKit] [VacuumKit]

theorem Tape.Stock.register {V : Vocalist R p C} {x : Tape P V.vox} {H : Fleet R p}
    {ω : FrostCode S.clock.totalDim} {Pch : Legend.Patch l} (a : x.Stock H)
    (pos : 0 < S.clock.totalDim) (per : Pch.Perennial)
    (winter : H.Winter Quake.InSeason Pch ω) (docks : P.Docks) :
    P.Register (H.ore S) := by
  exact (a.pantry pos per winter).register docks

end OAI.NumberTheory.Langlands.LatticeModifications.Lander
