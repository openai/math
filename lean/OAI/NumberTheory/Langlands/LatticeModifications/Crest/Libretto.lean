module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crest.Overture
public import OAI.NumberTheory.Langlands.LatticeModifications.Crest.Anthem
import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Climate

/-!
# Gate credentials

Given gate, every shore has Gleam (Passport, buyers) and
occupation is licensed. Stair and Annual conversion.
Compile Overture given Bed on each Shore.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crest

open Oasis Supply Stereo Author Lander Anchor Almanac Ministry PIT Cuisine.Tide Filter
open scoped Ac _root_.Topology

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {Fnd : Foundry B S} {s : Fnd.Shop} {p : Nat.Primes} {l : S.Scope p} {H : Fleet B.rates p}
  {m : Place.Actual B p} (h : m.Warranty s l H)
  {a : S.QuakeShape} {I : Type} {U : UFrame I}
  {D : Daylight S} {g : Dial l a}
  [Serre.Available.{0}]

variable {h}

variable (gate : Oasis.Gate D (rig h) g)
include gate

private lemma annual : AnnualPass D g :=
  fun p => have a := gate.pavilion.annual p.approval (fits p)
           ⟨a.1,fun x _ _ => a.2 x⟩

namespace Shore

variable (x : Shore h D g U)

lemma passport (k : Sticker I) (o : x.openFor k) : Passport (x.plan k) x.d k := by
  have month := gate.pavilion.static (x := x.well) x.lic o
  obtain ⟨_,ft⟩ := (fits x.lic.pass).exists
  filter_upwards [month.2] with i b
  exact ⟨_,_,(b x.t
    (x.lic.pass.approval.climate.toLegal.climate (.of_forall fun _ => rfl))
    ft).toRegistered⟩

lemma festival : Festival (rig h) x.well g (fun _ => x.b.W) :=
  (gate.opens x.lic).festival (.of_forall fun _ => x.w)

lemma gleam : x.Gleam := by
  have c := (x.festival gate).crew (.inl rfl)
  refine ⟨x.passport gate, fun k o => ?_, fun k b => ?_⟩
  · obtain ⟨Y,v,p⟩ := c.solo o.1
    exact ⟨Y,1,one_pos,⟨o.2,v⟩,p⟩
  · obtain ⟨a,p⟩ := c.runs.fee k b.2
    exact ⟨a,p,c.accepts b.2 p⟩

end Shore

omit gate

variable [Custodian.PrintingKit] [Dust.ChartKit] [Theme.GrowLaw]

private theorem step (gate : Oasis.Gate D (rig h) g)
    (p : Dreamland h D g) {roots} (u : Parade h D g roots) :
    Multi.Upgrade D (rig h) g roots := by
  intro b
  have stair : Stair m.outpost D h.plate.ask g roots FareRat :=
    fun l _ d _ _ u v e => b l u v e (d.eventually (eventually_ge_atTop _))
  intro _ _ _ l _ k
  exact p.arrived u (annual gate) stair l _ k

theorem libretto (st : Stock h)
    (make : Oasis.Gate D (rig h) g →
      ∀ {I : Type} {U : UFrame I} (x : Shore h D g U), x.Bed x.scroll) :
    Overture h D g where
  upgrade a b := by
    have p : Dreamland h D g :=
      ⟨st, Shore.gleam a, fun x => ⟨_,make a x⟩⟩
    have u : Parade h D g {g.b.root} := by
      intro _ _ x k o r e
      rw [show r = g.b.root from e]
      exact x.passport a k o
    have stair : Multi.Stairs D (rig h) g {g.b.root} :=
      fun l _ _ h k e _ d => level_singleton.mpr (b l h k e d)
    intro _ _ _ l _ k
    exact paid_singleton.mp (step a p u stair l k)
  more _ a := step a ⟨st, Shore.gleam a, fun x => ⟨_,make a x⟩⟩
  duet r _ _ x :=
    Shore.song st (x.gleam r.gate) (make r.gate x) fun _ =>
      r.crown x.lic

end OAI.NumberTheory.Langlands.LatticeModifications.Crest
