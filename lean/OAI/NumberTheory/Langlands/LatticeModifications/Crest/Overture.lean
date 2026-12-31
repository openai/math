module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crest.Shore
public import OAI.NumberTheory.Langlands.LatticeModifications.Crest.Rig
public import OAI.NumberTheory.Langlands.LatticeModifications.Persona.Year
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Shines
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Reign
public import OAI.NumberTheory.Langlands.LatticeModifications.Multi.Stairs
import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.FanColor
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Deck.Under
import OAI.NumberTheory.Langlands.LatticeModifications.Fitting
import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Climate

/-!
# Overture

Low ABI for actual Era URI. Given Warranty:

* Era upgrade step for a dial having its Gate (before Crowning).
* Reign → Shows actual Quest recipe on any Shore (static Ground).

*Inputs:* tape authority and licenses, and Quest Shines on every
Shore (`Sparkles`). To build a Shore see Shore.lean; needs
Album with correct fleet and width/depth behavior.
*Closure:* Crest.Opera.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crest

open Oasis Supply Stereo Author Lander Anchor Almanac Ministry PIT Cuisine.Tide Filter
open scoped Ac _root_.Topology

theorem prospectus_change {F : Type} [Field F] [NumberField F]
    {S : FieldSetup F} {B : Backdrop} [GenericKit.{0}] [VelocityKit.{0}] (o : Outpost B)
    {l : S.Scope o.p} {a : S.QuakeShape}
    (b : Banner l a) {I : Type} (T : I → Terrain l (fun _ => a)) (s : I → Shipment) (q) :
    prospectus o (b.withRoot q) T s = Multi.change q (prospectus o b T s) := rfl

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {B : Backdrop} [QLinear B.N]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {Fnd : Foundry B S} {s : Fnd.Shop} {p : Nat.Primes} {l : S.Scope p} {H : Fleet B.rates p}
  {m : Place.Actual B p} (h : m.Warranty s l H)
  {a : S.QuakeShape} {I : Type} {U : UFrame I}
  (D : Daylight S) (g : Dial l a)
  [Serre.Available.{0}]

open Cuisine

@[expose] section

namespace Shore
variable {h D g} (x : Shore h D g U)

abbrev sheet := Quest.recipe x.persona.cab x.persona.curtain g.j

def scroll : x.cv.Draft :=
  ⟨fun k => x.sheet.k k.fare (k.batch x.cv.lot)⟩

end Shore

def Sparkles : Prop :=
  ∀ {I : Type} {U : UFrame I} (x : Shore h D g U),
    Quest.Shines x.persona.cab x.persona.curtain g.j

/-- Root credentials on static Shores (for buyers who pass). -/
def Parade (roots : Set (l.RootDay a)) : Prop :=
  ∀ {I : Type} {U : UFrame I} (x : Shore h D g U)
    (k : Sticker I), x.openFor k →
      ∀ r ∈ roots, Passport (Visor.plan x.persona (g.b.withRoot r) k) x.d k

structure Overture : Prop where
  upgrade : Gate D (rig h) g → Oasis.Upgrade D (rig h) g
  more (roots) : Gate D (rig h) g → Parade h D g roots → Multi.Upgrade D (rig h) g roots
  duet : Reign D (rig h) g → ∀ {I : Type} {U : UFrame I} (x : Shore h D g U),
    x.cv.Shows (fun _ => x.t) g.b x.film g.High (g.price x.t) x.scroll

end

section
omit [GenericKit] [VelocityKit] [Wires.ExtensionKit] [Serre.Available]

theorem siteSnow {D : Daylight S} {t} (h : g.Open D t) {x}
    (w : g.pair.face.White x) (e : g.Low x) :
    Quest.Snow (g.site t) g.j x := by
  refine ⟨w, h.good.wide h.clear ?_ ?_ e.1.le e.2.le⟩
  · intro i
    exact Rat.cast_nonneg.mpr (w.nonneg i.val)
  · exact_mod_cast h.aperture

theorem siteRate (t x) : Quest.rate (g.site t) g.j x = g.price t x := by
  have e : (g.site t).polar (g.site t).F (fun i => (x i : ℝ)) = (g.patch t x).polar := by
    funext j
    rw [Mandate.Site.polar_sum, Finset.sum_apply]
    exact Finset.sum_attach _ (fun i => (x i : ℝ) * S.clock.len (t.colors i) j)
  rw [Quest.rate, e]
  rfl

theorem siteFee (t x) (Ω : Plaque S) :
    Quest.fee (g.site t) g.j x Ω = budget (g.price t x) Ω := by
  rw [Quest.fee, siteRate, mul_comm, Worth.mass, inf_idem]

end

namespace Shore

variable {h D g} (x : Shore h D g U)

omit [Serre.Available] in
theorem price (q Ω) :
    Quest.fee x.persona.site g.j q Ω = budget (g.price x.t q) Ω :=
  siteFee ..

theorem good
    (a : Quest.Shines x.persona.cab x.persona.curtain g.j) :
    Recipe.Good (Quest.station x.persona.cab) x.sheet g.Low
      (fun q => budget (g.price x.t q)) := by
  rw [← show Quest.fee x.persona.site g.j = _ from funext fun q => funext (x.price q)]
  exact a.good_on fun _ => siteSnow g x.lic.pass.approval.toOpen

end Shore

variable {h D g}

omit [GenericKit] [VelocityKit] [Wires.ExtensionKit] [Serre.Available] in
lemma fits {d : Deck U} {T t} (p : g.Pass D d T t) :
    ∀ᶠ i in U.f, Terrain.Fits g.pair.face (T i) := by
  obtain ⟨_,u,q,_⟩ := p.under
  filter_upwards [q.fits] with i w
  exact w.mono (u.covered p.covers)

omit [Serre.Available] in
lemma Shore.reprint (x : Shore h D g U) (k : Sticker I) (q) :
    Visor.plan x.persona (g.b.withRoot q) k = Multi.change q (x.plan k) :=
  prospectus_change m.outpost g.b _ _ q

lemma Parade.of_registers {roots}
    (registers : ∀ {I : Type} {U : UFrame I} (w : Slab m.outpost l a U),
      w.Licensed D (rig h).ask g → ∀ k, w.Orders g k →
        ∀ᶠ i in U.f, ∀ t, Terrain.Climate (w.d.epoch.inn i) g.pair.face w.T t →
          Terrain.Fits g.pair.face t →
          ∀ r ∈ roots, (Multi.change r (w.book m.outpost g k)).Registered
            (w.d.epoch.inn i) (w.stamp g k i) t) :
    Parade h D g roots := by
  intro I U x k o r hr
  rw [x.reprint]
  obtain ⟨_,ft⟩ := (fits x.lic.pass).exists
  filter_upwards [registers x.well x.lic k o] with i b
  exact ⟨_,_,b x.t
    (x.lic.pass.approval.climate.toLegal.climate (.of_forall fun _ => rfl)) ft r hr⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Crest
