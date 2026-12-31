module

public import OAI.NumberTheory.Langlands.LatticeModifications.Aura.Fusion
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Column
public import OAI.NumberTheory.Langlands.LatticeModifications.Crest.Overture
public import OAI.NumberTheory.Langlands.LatticeModifications.Daylight.Temperate
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Scene.SoloCred
import OAI.NumberTheory.Langlands.LatticeModifications.Almanac.Divide

/-!
# Mixed spend and orbit ignition: the encore of a performance

Discharge fusion inputs via Gate, Overture and Master using
equal spend (jointly at admissible nodes); apply at a sticker.
-/

public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Aura

open Oasis Supply Almanac Crest Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {B : Backdrop} {G : Foundry B S} {s : G.Shop}
  {D : Daylight S} {a : S.QuakeShape}

section

variable {o : Outpost B} {l : S.Scope o.p} {g : Dial l a} {R : Rig s o l}

lemma bisection (master : Master o l) : Bisection o l := by
  intro _ _ _ _ _ _ _ _ _ across invests W ht
  exact Placard.splitW master.shine across invests ⟨1,one_pos,ht.eventually (eventually_ge_atTop 1)⟩

lemma stairs (h : Igniter D R g) : Multi.Stairs D R g (range D g) := by
  intro I U x lic k k' ord ord' e W run Ω A d gd n
  exact h.equal_spend lic run ord ord' e d (fun j => (gd j).1.1) (fun j => (gd j).2) n

omit [VelocityKit] [Serre.Available] in
lemma mixed {I : Type} {U : UFrame I}
    {T : I → Terrain l (fun _ => a)} {s : I → Shipment}
    {b : Anchor.Banner l a} {P : Placard o b T s} {μ Z}
    (paid : Multi.Paid Z FareRat U P μ) :
    Mixed P U μ Z := by
  intro W ht Ω A x d gd
  let e : A → b.Plaint (venues T) := fun j => ⟨(d j).port,(d j).q,(d j).c⟩
  have k : (widthTariff o T s U W).Upper (fun j => P.saleW W (e j)) (budget μ Ω) :=
    paid W ht Ω e fun j =>
      ⟨Multi.good_iff.mpr ⟨_,(gd j).1,(gd j).2.1⟩,(gd j).2.2⟩
  have same (j) : (view P (x j)).sale (d j) = P.sale (e j) :=
    Multi.sale_change (x j) P (e j)
  unfold Placard.saleW
  simp only [same]
  exact k

end

open Cuisine Tide PIT

variable [OpenWater] [HarborCore] [Coast] [Wires.ExtensionKit.{0,0}]

section

variable [QLinear B.N]
  {p : Nat.Primes} {l : S.Scope p} {H : Fleet B.rates p} {m : Place.Actual B p}
  {h : m.Warranty s l H} {g : Dial l a}

theorem encore
    (gate : Gate D (rig h) g) (music : Overture h D g)
    (master : Master m.outpost l) :
    Run D m.outpost (rig h).ask g (range D g) := by
  have service : Kindling D m.outpost l a := fun f p => gate.hw.lights.settles f p
  have parade : Parade h D g (range D g) := by
    apply Parade.of_registers
    exact fun _ lic _ ord => registers (o := m.outpost) lic service ord
  apply fusion service master (bisection master)
  intro _ _ _ lic _ _ ord
  exact mixed (music.more _ gate parade (stairs (gate.igniter master)) lic ord)

end

open ArithmeticIntersections Arith ArithmeticShtukas Gig

variable [HaveSun] [Theme.GrowLaw] {W : Palace S}

theorem glow {base : Daylight S} (le : base ≤ D) (u : D.Uniform)
    (authority : ∀ p, S.Strong p → ∀ e (l : S.Scope p), Master (W.o p e) l)
    (warranty : ∀ p, S.Strong p → ∀ e l,
      ∃ h : (W.act p e).Warranty W.shop l (W.fleet p), h.plate.Warm (W.bg.fuel S))
    (opera : ∀ p, S.Strong p → ∀ e l (h : (W.act p e).Warranty W.shop l (W.fleet p))
      {a : S.QuakeShape} (g : Dial l a), Gate D (rig h) g ∧ Overture h D g) :
    Glow W base := by
  intro P a t θ j scene I U d m rank z focal high
  obtain ⟨h,warm⟩ := warranty P.p P.strong P.e P.l
  obtain ⟨gate,music⟩ := opera _ P.strong _ _ h (θ.dial j)
  have login : Login (a := a) (rig h).ask := by
    intro I U d f T under season valid
    exact (warm.hearth (e := fun _ => 1) season (.of_forall fun _ => le_rfl)).can under valid
  apply desk_lit ((scene.cred rank).checkout scene.pos) login _ rank focal high
  apply fusion_all (encore gate music (authority _ P.strong _ _))
  exact fun _ _ r => (le _ _ _).trans_eq (u _ _ _ _)

end OAI.NumberTheory.Langlands.LatticeModifications.Aura
