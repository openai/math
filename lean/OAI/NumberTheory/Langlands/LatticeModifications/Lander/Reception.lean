module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Barrel
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Hotel
public import OAI.NumberTheory.Langlands.LatticeModifications.Fired
public import OAI.NumberTheory.Langlands.LatticeModifications.Winter
public import OAI.NumberTheory.Langlands.LatticeModifications.Perennial
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Toolbelt
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Cache

/-!
# Guests light the winter boiler
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace Lander

open CategoryTheory.Langlands
open Filter Supply Costume
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
  {K : Ac.{0}} [Tensor K] {E : Costumer K} {s : Script} {P : Plate l E s}

variable {f : Face} {T : I → Terrain l y} {t : Terrain l y}
  {e : I → ℝ} {m : I → s.Record} {B : Tray} {tray : I → Tray}

open Vacuum Boiler Kiln

lemma Day.bounty [SprintKit] (h : Day P U f T t e m B tray)
    {q : Fuel} (pos : 0 < q.d) (d : q.d = S.clock.totalDim)
    {A} (a : A ⊆ B.badges) :
    ∀ᶠ i in U.f, (q.rates (T i).sched (tray i)).unit A =
      (T i).bounty q (Tape.filmZoom m i) A := by
  filter_upwards [h.race.sync, (h.sprint pos).2] with i sync align
  rw [align.unit d (sync.badges ▸ a), Terrain.bounty, h.withZoom a,
    Terrain.unit_withZoom]
  rfl

lemma Day.express [SprintKit] (h : Day P U f T t e m B tray)
    {q : Fuel} (pos : 0 < q.d) (d : q.d = S.clock.totalDim) (g : Face) :
    Terrain.Express U (Tape.filmZoom m) T q (B.shelf g)
      (fun i => q.rates (T i).sched (tray i)) where
  fast hx hy _ k := by
    rw [h.micro hy,h.micro hx]
    exact (h.race.lags hx hy).mp k
  speed hx hy := (h.sprint pos).1 _ hx _ hy
  exact a _ := h.bounty pos d a

lemma fires [Dust.ChartKit]
    (o : E.On) (b : P.actor.Ready) (gen : P.win.General)
    {r : s.Record} (h : r.Sound) (e : ℝ) :
    Boiler.Fired (P.win.locker e).gear r.tray.badges (P.actor.chart r).mill := by
  let lit := o.mill h.names
  let rd := gen.ready e
  let v := b.valid _ h
  apply Boiler.Fired.of_chart rd.on lit.valid lit.heated v.quotient v.separates
  have eq : (P.win.locker e).gear.c.rank = _ := funext rd.rank
  rw [eq]
  exact chart_light o b.toStaffed h.names

namespace Guest

variable (g : Guest P U f T t e m B tray)
include g

lemma high : ∀ᶠ i in U.f, 0 < e i := g.wide.mono fun _ => one_pos.trans_le

lemma wide_gear (gen : P.win.General) :
    ∀ᶠ i in U.f, 1 ≤ (P.win.locker (e i)).gear.c.W :=
  g.wide.mono fun _ hw => hw.trans (gen.width (one_pos.trans_le hw)).ge

lemma fires_guest [Dust.ChartKit] (o : E.On) (b : P.actor.Ready) (gen : P.win.General) :
    ∀ᶠ i in U.f, Boiler.Fired (P.win.locker (e i)).gear B.badges (P.actor.chart (m i)).mill := by
  filter_upwards [g.day.sound,g.day.race.sync,g.eq] with i s sync eq
  have recEq : m i = patched m tray i := by
    change m i = {(m i) with tray := tray i}
    rw [← eq]
  rw [recEq, sync.badges]
  exact fires o b gen s.1 _

end Guest

variable
  [GenericKit.{0}] [VelocityKit.{0}] {L : LabelKit} {R : RateAtlas L}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [StarTensor C] [WindowTensor C]
  {V : Vocalist R p C} {x : Tape P V.vox} {H : Fleet R p}

abbrev repaired (x : Tape P V.vox) (m : I → s.Record) (tray : I → Tray) (e : I → ℝ) :=
  fun i => x.replay (m i) (e i) (some (tray i))

namespace Guest

variable (g : Guest P U f T t e m B tray)
include g

lemma morning (a : x.Stock H) :
    Spark.Morning (repaired x m tray e) U H f T t B.badges :=
  g.day.replay_morning g.eq a.auth

lemma plugged (a : x.Stock H) :
    Spark.Plugged (fun _ => V) (repaired x m tray e) U B.badges :=
  a.plugged g.day.masked g.high

end Guest

open FieldSetup.Scope

variable [Dust.ChartKit] [SprintKit] {ω : FrostCode S.clock.totalDim}

private lemma Guest.toast {L} {mN} (g : Guest P U f T t e m B tray)
    (pos : 0 < S.clock.totalDim) (a : x.Stock H)
    (steam : H.Steams Quake.InSeason f L mN ω) (ht : t ∈ L) (face : Face) :
    Toast P U e m B face S.clock.totalDim
      (fun i => (H.ore S).rates (T i).sched (tray i)) (ω.dial mN) (t.volume f) := by
  have := g.day.ci
  obtain ⟨s,q⟩ := steam mN le_rfl (B := B.shelf face)
    (m := fun i => (P.actor.chart (m i)).mill) (k := repaired x m tray e)
    ht g.day.fits.inSeason (fun _ => a.member)
    (g.morning a) (g.plugged a)
    (g.day.express pos rfl _)
    (g.fires_guest a.auth.costumer a.auth.ready a.auth.general)
    (.inr (g.wide_gear a.auth.general))
  exact ⟨s,q⟩

lemma Tape.Stock.hotel {Pch : Legend.Patch l} (a : x.Stock H)
    (pos : 0 < S.clock.totalDim) (per : Pch.Perennial)
    (winter : H.Winter Quake.InSeason Pch ω) :
    Hotel P (H.ore S) where
  pos := pos
  costumer := a.auth.costumer
  ready := a.auth.ready
  general := a.auth.general
  cache h _ sub := by
    obtain ⟨L,reel,n,w,cov,r,v⟩ := cache per h
    obtain ⟨mN,s⟩ := winter.steams _ L w cov
    refine ⟨L,ω.dial mN,reel,n,?_,r sub⟩
    intro I U T t _ _ _ _ g ht
    obtain ⟨θ,eq⟩ := v t ht
    exact ⟨θ,eq.symm ▸ g.toast pos a s ht _⟩

end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
