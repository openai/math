module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face.White
public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Color
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Day
public import OAI.NumberTheory.Langlands.LatticeModifications.Kiln.Steam
public import OAI.NumberTheory.Langlands.LatticeModifications.Fire.Fire

/-!
# Era heat licence for actual deployment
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

abbrev patched (m : I → s.Record) (tray : I → Tray) (i : I) :=
  Tape.patch (m i) (some (tray i))

/-- Actual shooting era. The books use `m`; its patch
records the intended trajectory where tray repairs are needed. -/
structure Guest (P : Plate l E s) (U : UFrame I) (f : Face) (T : I → Terrain l y)
    (t : Terrain l y) (e : I → ℝ) (m : I → s.Record) (B : Tray) (tray : I → Tray) :
    Prop where
  day : Day P U f T t e (patched m tray) B tray
  wide : ∀ᶠ i in U.f, 1 ≤ e i
  eq : ∀ᶠ i in U.f, (m i).tray = tray i

/-- Actual heat emissions for one race, uniform settings localized
to climates near a fitted terrain. -/
structure Toast (P : Plate l E s) (U : UFrame I) (e : I → ℝ) (m : I → s.Record)
    (B : Tray) (g : Face) (d : ℕ) (r : I → RateCard) (D : Dial) (v : Volume) : Prop where
  steam : Steam U (B.shelf g) D r
    (fun i => (P.win.locker (e i)).gear) (fun i => (P.actor.chart (m i)).mill) v
  ashes : Fire.Ashes U (B.shelf g) d r
    (fun i => (P.win.locker (e i)).c.counter) (fun i => (P.actor.chart (m i)).book)

def Hosts (P : Plate l E s) (q : Fuel) (f g : Face) (L : Set (Terrain l y))
    (D : Dial) (V : Album) : Prop :=
  ∀ {I : Type} {U : UFrame I} {T : I → Terrain l y} {t e m B tray},
    Guest P U f T t e m B tray → t ∈ L →
      ∃ θ, Toast P U e m B g q.d (fun i => q.rates (T i).sched (tray i)) D (V.vol θ)

def Ripe (V : Album) (g : Face) : Prop :=
  ∀ θ w, g.White w → ∀ i ∈ g.slots,
    0 < V.vol θ i (restrict (fun j => (w j : ℝ)) i)

/-- Actor reliably fields heat. -/
structure Hotel (P : Plate l E s) (q : Fuel) : Prop where
  pos : 0 < q.d
  costumer : E.On
  ready : P.actor.Ready
  general : P.win.General
  cache {y : ℕ → S.QuakeShape} {f g : Face} {t : Terrain l y} :
    Terrain.Fits f t → g.Nonempty → g ⊆ f →
    ∃ L D V, Terrain.NearFit f t L ∧ Hosts P q f g L D V ∧ Ripe V g

end Lander
end OAI.NumberTheory.Langlands.LatticeModifications
