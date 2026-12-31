module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Proxy
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Face.Lip
public import OAI.NumberTheory.Langlands.LatticeModifications.BP.CouponLaw.Loom
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Payor
public import OAI.NumberTheory.Langlands.Credited

/-!
# Pay the creator at a slim appointment

Assume the physical Slim XP pulse is purchased (horizontal Punch),
and Rich palette gate is available. Assume that on Rich width
pulse (any fresh vertical receipt):

* Sage: directions with zero panels are quiet on XP;
* we always have exact credit at the Rich wage (through the
  specified wedge writer), uniform in width.

Then on the Slim rank pulse we get exact credit (through any Slim writer
promoting to the specified one), at the pullback of the Rich rank
salary. Need no Rich horizontal XP purchase.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Rush XP Moray Filigree Wall _root_.Filter _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  (W : Palace S) [W.Installed]

namespace Pulp

variable {W} (P : Pulp W)

abbrev kioskXP (G : Face) (a : ℚ) (o : P.toDonor.Opals) (m : Seal.Mode) (H : ℝ) :=
  (P.lights P.pol o (fun _ => H)).gadget frame G a (P.terminal P.pol).data m

def Sage (G : Face) (a : ℚ) (o : P.toDonor.Opals) (m : Seal.Mode) : Prop :=
  ∀ H, 1 ≤ H → ∀ x, P.panels G x = 0 →
    (P.kioskXP G a o m H).V.P.Silent (duo x 0)

def Attic (G : Face) (a : ℚ) (o : P.toDonor.Opals) (m : Seal.Mode)
    (w : Venue.Writer (Option G)) (μ : P.Posting P.pol G m) : Prop :=
  ∃ k, ∀ H, 1 ≤ H →
    BP.Credit m (railPath G) (P.kioskXP G a o m H) (some w) k (μ H)

end Pulp

structure Overhang (D : Daylight S) (r : Reservoir) (c : Census) : Prop where
  buy
    {P : Pulp W} {g : Rise P.l Unit} {z : g.Tags} {d : Diadem g}
    {k : Crown d} {G₀ G : Face} {j : ℕ} :
    P.Brief z G j k c → P.Thin G₀ G →
    ∀ {M : Pantry g} {K₀ f o}, P.Punch D r M K₀ G₀ j f o →
    ∀ {K}, Cove g K P.t G j →
    ∀ {a}, a ∈ Set.Ioo 0 (M.rate D K₀) → a < M.rate D K →
    ∀ {m : Seal.Mode} {u μ},
      (∀ {o'}, M.Clear (o := P.out) D r K P.t G j f o' →
        P.Sage G a o' m ∧ P.Attic G a o' m (Venue.promote (G₀.hem G) u) μ) →
    ∀ {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V} {w : J → ℝ},
    b.Far w → ∀ {i : P.SeatPad U},
    (P.patch I).Fits ⊤ G P.face i →
    ∀ {χ}, P.Credited P.pol G m b w i μ χ →
    ∃ K', BP.Credit m (railPath G₀)
      ((P.seat.lights o I).gadget U G₀ a i.data m)
      (some u) K' (χ ∘ (P.rankEntry m G₀ G i).obj)

  buy_proxy
    {P : Pulp W} {g : Rise P.l Unit} {z : g.Tags} {d : Diadem g}
    {k : Crown d} {G₀ G : Face} {j : ℕ} :
    P.Brief z G j k c → P.Thin G₀ G →
    ∀ {M : Pantry g} {K₀ f o}, P.Punch D r M K₀ G₀ j f o →
    ∀ {K}, Cove g K P.t G j →
    ∀ {a}, a ∈ Set.Ioo 0 (M.rate D K₀) → a < M.rate D K →
    ∀ {m : Seal.Mode} {u μ},
      (∀ {o'}, M.Clear (o := P.out) D r K P.t G j f o' →
        P.Sage G a o' m ∧ P.Attic G a o' m (Venue.promote (G₀.hem G) u) μ) →
    ∀ {I J : Type} {U : UFrame I} {V : UFrame J} {b : U.Branch V} {w : J → ℝ},
    b.Far w → ∀ {i i' : P.SeatPad U},
    (P.patch I).Fits ⊤ G₀ P.face i →
    (P.patch I).Fits ⊤ G P.face i' → i.tempo ≤ i'.tempo →
    ∀ {χ}, P.Credited P.pol G m b w i' μ χ →
    ∃ K', BP.Credit m (railPath G₀)
      ((P.seat.lights o I).gadget U G₀ a i.data m)
      (some u) K' (χ ∘ (P.rankProxy m G₀ G i i').obj)

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
