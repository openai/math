module

public import OAI.NumberTheory.Langlands.LatticeModifications.Upper
public import OAI.NumberTheory.Langlands.LatticeModifications.Union.Foyer.Pin

/-!
# Sum-width authority
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

namespace Piazza

open ArithmeticIntersections Arith Supply Emission Solo KH Filter Moray Wall Filigree PIT _root_.OAI.NumberTheory.Langlands.LatticeModifications.Union

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
  {W : Palace S} {P : Pulp W} {I ι : Type}

structure View (s : Foyer P I) (b : Ribbon P.out S) (y : ℚ) (x : Qty) : Prop where
  shown : Shown s.wa s.U s.G s.m x (fun _ => b) y
  squeeze : PIT.Squeeze s.station x x (s.badge b y) (s.badge b y)

lemma View.slit {s : Foyer P I} {b : Ribbon P.out S} {y : ℚ} {x : Qty} (v : View s b y x)
    (t : ℝ) : PIT.Squeeze s.station x x (s.slit b y t) (s.slit b y t) :=
  .push _ (.of_forall (slit_compat s.wa s.m s.H t)) v.squeeze

/-- Meets and spanning pairs at a single high width. -/
structure Junction (s : Foyer P I) [Fintype ι] (o : ι → Ribbon P.out S) (y : ℚ)
    (x : Qty) : Prop where
  bu (k : ι) (a : Finset ι) (hk : k ∉ a) :
    OrdLE s.station x ⊤ (s.badge (o k) y ⊔ Union.meet a (fun i => s.badge (o i) y))
  left : OrdLE s.station x (Union.meet Finset.univ (fun i => s.badge (o i) y)) (s.badge (Finset.univ.sup o) y)
  right : OrdLE s.station x (s.badge (Finset.univ.sup o) y) (Union.meet Finset.univ (fun i => s.badge (o i) y))

structure Law (W : Palace S) (D : Daylight S) (r : Reservoir) : Prop where
  view {P : Pulp W} {I ι : Type} [Fintype ι] {s : Foyer P I}
    {K j} {g : Rise P.l Unit} {bare : Pantry g} {M : ι → Pantry g}
    {v : ι → S.FanMap} {o : ι → Ribbon P.out S} {y} : s.Brace D r K j bare M v o → 0 ≤ y →
    ∀ᶠ x in XP.highSum s.G, View s (Finset.univ.sup o) y x
  split {P : Pulp W} {I ι : Type} [Fintype ι] {s : Foyer P I}
    {K j} {g : Rise P.l Unit} {bare : Pantry g} {M : ι → Pantry g}
    {v : ι → S.FanMap} {o : ι → Ribbon P.out S} {y} : s.Brace D r K j bare M v o → 0 ≤ y →
    ∀ᶠ x in XP.highSum s.G, Junction s o y x

end Piazza
end OAI.NumberTheory.Langlands.LatticeModifications
