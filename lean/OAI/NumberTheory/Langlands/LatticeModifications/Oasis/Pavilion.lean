module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fuel
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.FareChit
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Well.Flash
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Vera
public import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Route

@[expose] public section

set_option autoImplicit false

noncomputable section

/-!
# Static ignition on deck epochs

Exact route, with deck badge zoom. Approval, registration and all-speed
point dawns at any month climate.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Well

open Filter Supply Stereo Almanac

abbrev itinerary {I : Type} (z : I → Badge → ℕ) (k : Sticker I)
    (x y : ℕ) (i : I) : Route I :=
  ⟨((k.onSlots {x}).bag i).pay, ((k.onSlots {y}).bag i).pay, (k.bag i).pay, z⟩

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {I : Type} {U : UFrame I} {s : Script}

abbrev stamp {p : Nat.Primes} {l : S.Scope p} (x : Well l a U s) (g : Dial l a) (k : Sticker I) (i : I) :=
  itinerary x.zoom k g.b.x g.b.z i

structure Month (o : Outpost B) {l : S.Scope o.p}
    (x : Well l a U s) (D : Daylight S) (g : Dial l a) (k : Sticker I)
    (i : I) (t : Terrain l fun _ => a) : Prop
    extends (x.book o g k).Registered (x.d.epoch.inn i) (x.stamp g k i) t where
  approval : g.Approval D (x.d.epoch.inn i) x.T t
  frame : Terrain.On (x.d.epoch.inn i) g.pair.face (x.stamp g k i).A x.zoom
  dawnX (f : Fleck (venues x.T) g.b.x) :
    f.FirstLight (x.d.epoch.inn i) g.b.root →
    S.clock.Native o.p (a.order false) f.blot.w →
    (∀ j, g.σ / 2 ≤ f.blot.w j) →
    D.Morn (x.d.epoch.inn i) x.T t x.zoom (x.stamp g k i).X f g.j
  dawnY (f : Fleck (venues x.T) g.b.z) :
    f.FirstLight (x.d.epoch.inn i) g.b.root →
    S.clock.Native o.p (a.order false) f.blot.w →
    (∀ j, g.σ / 2 ≤ f.blot.w j) →
    D.Morn (x.d.epoch.inn i) x.T t x.zoom (x.stamp g k i).Y f g.j

def Static (o : Outpost B) {l : S.Scope o.p}
    (x : Well l a U s) (D : Daylight S) (g : Dial l a) (k : Sticker I) : Prop :=
  Terrain.Season.In g.pair.face x.T x.d.epoch ∧
    ∀ᶠ i in U.f, ∀ t,
      Terrain.Climate (x.d.epoch.inn i) g.pair.face x.T t → Terrain.Fits g.pair.face t →
      x.Month o D g k i t

end OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Well

/-!
# Warm years at high fare

Access to a contact stock manifest uniform over actual wells.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oasis

open Stereo Almanac PIT

variable [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop}
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {I : Type} {U : UFrame I} {s : Script}

def Dial.Tuned {p : Nat.Primes} {l : S.Scope p}
    (g : Dial l a) (t : Terrain l fun _ => a) (ρ : ℝ) :=
  TagSynch ρ (t.venue.tag g.pair.x) (fun _ => Tag.residual p _)

structure Pavilion (D : Daylight S) (o : Outpost B) {l : S.Scope o.p}
    (ask : Terrain l (fun _ => a) → s.Request) (g : Dial l a) : Prop where
  annual : Annual D g
  flash {I : Type} {U : UFrame I} {x : Well l a U s} :
    x.Licensed D ask g → x.StageLight D g
  static {I : Type} {U : UFrame I} {x : Well l a U s} {k} :
    x.Licensed D ask g → x.Orders g k → x.Static o D g k
  uniform {t w ρ} : g.Open D t → g.pair.face.White w → g.High w → 0 < ρ →
    ∃ m : Manifest g.b g.n (g.price t w),
      ∀ {I : Type} {U : UFrame I} {x : Well l a U s},
        x.Licensed D ask g →
        (∀ c ∈ g.pair.face, x.t.colors c = t.colors c) → g.Tuned x.t ρ →
        ∀ k : Sticker I, x.Orders g k → k.fare = w → (x.book o g k).Equipped U m

lemma Pavilion.credentials {D : Daylight S} {ask} {g : Dial l a}
    (h : Pavilion D o (s := s) ask g)
    {x : Well l a U s} {k} (lic : x.Licensed D ask g) (orders : x.Orders g k) :
    (x.book o g k).Credentials U g.n (g.price x.t k.fare) := by
  obtain ⟨ρ,p,tune⟩ := TagSynch.residual (x.t.venue.tag g.pair.x)
  obtain ⟨m,all⟩ := h.uniform lic.pass.approval.toOpen orders.1.white orders.2 p
  exact (Placard.credentials_iff ..).mpr ⟨m,all lic (fun _ _ => rfl) tune _ orders rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Oasis

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Well

open Filter Stereo

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {a : S.QuakeShape} {I : Type} {U : UFrame I} {s : Script}

/-- Measurement compatibility at every lit sticker. -/
def Meter (x : Well l a U s) (q : Fuel) : Prop :=
  ∀ {f} {k : Sticker I}, k.Lit (x.m.station U f) →
    ∀ᶠ i in U.f, (x.m.station U f).unit k.mark i =
      q.ribbon (k.word x.m.tray i) * (x.T i).unit q.gears (k.word x.m.tray i)

end OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Well
