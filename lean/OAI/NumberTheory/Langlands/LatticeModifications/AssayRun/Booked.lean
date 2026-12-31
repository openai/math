module

public import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Showing
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Shooting
public import OAI.NumberTheory.Langlands.LatticeModifications.AssayRun.Market

/-!
# Positive word assays on authentic tapes

In a booked shooting with warranty, assays of seeds at the exact
deck epoch. All words at each successful year.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.AssayRun

open Filter _root_.Topology Supply _root_.OAI.NumberTheory.Langlands.LatticeModifications.Place Lander

variable [GenericKit.{0}] [Wires.ExtensionKit.{0,0}] [VelocityKit.{0}]
    {B : Backdrop} [QLinear B.N]
    {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {g : Foundry B S} {s : g.Shop}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {m : Actual B p} {H : Fleet B.rates p} {w : m.Warranty s l H}
    {I : Type} {f : Face} {T : I → Terrain l y} {t : Terrain l y}

variable {U : UFrame I} (a : Shooting w.tape U y)

/-- Loupe as used on shooting days (uses the replay zoom on the nose). -/
def projection (i : I) : Loupe I := ⟨a.year i, a.mask i, a.z⟩

lemma projection_eq (b : a.Booked f) (i : I) :
    projection a i = design a.d i := by
  have z : a.z = (design a.d i).zoom := by
    funext j
    exact congrArg Tray.badgeZoom (b.back j)
  unfold projection
  rw [z]
  rfl

/-- A campaign that can be checked against its replay. -/
def Matinee (f : Face) (i : I) : Prop :=
  Inspected m.outpost (projection a i) f a.T a.m.plan

lemma Matinee.season {i : I} (mi : Matinee a f i) :
    Terrain.Season (a.year i) f a.T :=
  Inspected.season mi

lemma Matinee.seed {i : I} (mi : Matinee a f i)
    (cl : Terrain.Climate (a.year i) f a.T t)
    (ft : Terrain.Fits f t)
    {A : Badges} (sub : A ⊆ a.mask i) (ne : A.Nonempty) :
    Verdict (o := m.outpost) (projection a i) f a.T t A (fun j => (a.series j).seed A) :=
  Inspected.verdict mi t ft cl A sub ne

lemma booked (auth : w.tape.Auth H) (b : a.Booked f) :
    ∀ᶠ i in U.f, Matinee a f i := by
  filter_upwards [inspectActual auth b.under b.ok.toOK b.winter] with i hi
  unfold Matinee
  rwa [projection_eq a b]

lemma market_booked (b : a.Booked f) :
    Marketable a.d a.m B.gears (fun i => (a.T i).sched) :=
  marketable b.under.valid b.ok _ _ (fun _ => rfl)

end OAI.NumberTheory.Langlands.LatticeModifications.AssayRun
