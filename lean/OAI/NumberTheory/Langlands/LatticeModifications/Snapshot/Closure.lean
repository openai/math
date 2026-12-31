module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Flare.Sparks
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Procession
public import OAI.NumberTheory.Langlands.LatticeModifications.Linen.Certificate
public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Menu
public import OAI.ArithmeticGeometry.Langlands.LatticeModifications.Data
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TileConcrete

import OAI.NumberTheory.Langlands.LatticeModifications.BridgeClosed
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Hue
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.LockerClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PairInvariantClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.PlumeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Linen.RialtoClosure

/-!
# Local marker provisioning

For Pair deployment.
In particular, at a marker with closed pin (on special fiber),
`Local.equipped` allows choice of *any* normal polynomial meeting
the `Linen.Fits` criterion on that special fiber.
Thus also no circularity when designing e.g. width palettes to
suit a specific such choice (given the other Snapshot guarantees).

Daytime wrapper. Uses `Procession` for actual issuance,
`loom` to accommodate that choice, and `Menu` to supply stock.
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Snapshot

open _root_.Filter Wall Moray
open scoped AG.Concrete Concrete

variable
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

structure Local (r : Reservoir) (g : Rise l Unit)
    [MarkActionLaws (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E]
    (c : (g.shape g.base).Center) (z : c.Quill) : Prop where
  chart : ∃ s : c.Pavilion, z.Fits s ∧ s.Proper
  graph : ∃ q, c.Spec z q
  polynomial : ∃ n, Linen.Fits (c.trim z) c.idx n
  equipped : AG.ClosedImm (Linen.pin (c.trim z)) →
    ∀ {s : c.Pavilion} {q n}, z.Fits s → s.Proper → c.Spec z q → Linen.Fits (c.trim z) c.idx n →
      ∃ j : c.Jamboree z s q, ∃ Y,
        j.maker = n ∧ (Salon.marker j Y).Stock r ∧ j.flare.Sparks ∧ j.flare.Festival r ∧
          j.form = c.centerForm z n

theorem daytime_local [DayKit] :
    ∀ᶠ t in Day.daytime, ∀ p (l : t.S.Scope p),
      ∃ _inst : MarkActionLaws (l.roster Unit).p (l.roster Unit).k (l.roster Unit).n (l.roster Unit).E,
        ∀ g : Rise l Unit, g.Ordinary → ∀ c z, Local t.r g c z := by
  let := haveBridge
  apply (Day.eventually_r Reservoir.wellspring.fits).mono
  intro t w p l
  refine ⟨Concrete.rationalInvariance .., fun g o c z => ?_⟩
  have menu := (Closure.armoire (l.portrait _) w g o).menu
  obtain ⟨pro, par⟩ := Closure.procession _ (g.rankOne g.base) w
  refine ⟨par.chart c z, par.graph c z, ?_, ?_⟩
  · obtain ⟨s, hs, hp⟩ := par.chart c z
    obtain ⟨q, hq⟩ := par.graph c z
    obtain ⟨ti⟩ := (pro c z s q hs hp hq).1
    exact ⟨ti.maker, (Linen.loom (c := c) _ ti.writ).fits⟩
  · intro closed s q n hs hp hq fit
    obtain ⟨⟨ti⟩, issue⟩ := pro c z s q hs hp hq
    obtain ⟨j, fest, maker, _, form⟩ := issue ti n fit.1 fit.2.1
      ((Linen.loom (c := c) _ ti.writ).train closed n fit)
    obtain ⟨Y, stock⟩ := menu.marker c s hp
    exact ⟨j, Y, maker, stock j fest.tour fest.ready, (@fun _ => fest.jets), fest, form⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Snapshot
