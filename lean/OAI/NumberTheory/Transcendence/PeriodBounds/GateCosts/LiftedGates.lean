module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.QuantumWire
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.Delay

/-!
# FourierGateBounds gates

For the system of *Arithmetic estimates* D2.
Present a register at some replica stage (and, e.g., in
coordinates grouping its labels in a single page). This lets us
talk about a gate given simply as a sequence of matrices.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation

abbrev Track (F : ThermalInput) := F.J → Safe F.b.arch

variable [OperatorBounds] [Stabilize.{1,1}] [Digit] {F : ThermalInput} [F.Policy] {m : ℕ}

abbrev FourierGates (X : Track F) := ∀ j, Tube (X j)

/-- A reel presented at stage m in chosen coordinates.
`board` maps from these coordinates to the native ones. -/
structure Cart (m : ℕ) (X : Track F) where
  reel : Reel F.sea.Reg
  birth : reel.birth ≤ m
  board : ∀ j, X j ⇝ ((reel.obj m).obj j).val

namespace Cart

variable {X Y : Track F}

abbrev ofReel (r : Reel F.sea.Reg) (h : r.birth ≤ m) :
    Cart m (fun j => ((r.obj m).obj j).val) :=
  ⟨r,h,fun _ => idG⟩

abbrev pair (c : Cart m X) (d : Cart m Y) : Cart m (fun j => X j ◇ Y j) :=
  ⟨c.reel ◇ d.reel, max_le c.birth d.birth, fun j => c.board j ⨷ d.board j⟩

abbrev turn (c : Cart m X) (e : ∀ j, Y j ⇝ X j) : Cart m Y :=
  ⟨c.reel, c.birth, fun j => e j ⨟ c.board j⟩

variable (c : Cart m X)

abbrev Port := c.reel.obj m

def Load (x : ∀ j, Dome F.C F.Bin (X j)) (p : F.room c.reel) : Prop :=
  F.Paint m (fun j => run (c.board j) (x j)) p

def Lineup (g : FourierGates X) (q : c.Port ⇝ c.Port) : Prop :=
  ∀ j, F.hatch q j = invG (c.board j) ⨟ glide (g j) ⨟ c.board j

/-- DiskReturn-defined on the pointed limit in these coordinates. -/
def Usable (g : FourierGates X) : Prop :=
  (∀ j, BoundedSurj (g j)) ∧ ∃ q, c.Lineup g q

open Classical in
def cog (g : FourierGates X) : c.Port ⇝ c.Port :=
  if h : c.Usable g then h.2.choose else idG

/-- The gate action on stabilized states. Used with `Usable`. -/
def act (g : FourierGates X) : F.room c.reel → F.room c.reel :=
  Reel.perform c.birth c.birth (c.cog g)

def fee (p : F.room c.reel) (g : FourierGates X) : ℝ :=
  dist (c.act g p) p

structure Deal (p : F.room c.reel) (g : FourierGates X) (r : ℝ) : Prop where
  usable : c.Usable g
  le : c.fee p g ≤ r

end Cart

section
variable (F) (m : ℕ) [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
  (Q : Type) [Finite Q] [Nonempty Q]

/-- Quantum wire based on a page; the cart and the states
with their representatives. -/
structure QuantumRegister (n : ℕ) where
  bed : Cart m (fun _ => F.page n Q)
  ice : ℝ → F.room bed.reel
  load t : bed.Load (fun _ => quantumWire F n Q t) (ice t)

variable [F.Admit Q]

abbrev white : Cart m (fun _ => F.page m Q) :=
  Cart.ofReel (F.fresh Q) (Nat.zero_le m)

abbrev frost (t : ℝ) := F.tile Q t t

abbrev black : Cart m (fun _ => F.page m Q) :=
  Cart.ofReel (F.old Q) (Nat.zero_le m)

abbrev lateWhite (d : ℕ) (hd : d ≤ m) : Cart m (fun _ => F.page (m-d) Q) :=
  Cart.ofReel ((F.fresh Q).delay d) hd

abbrev lateBlack (d : ℕ) (hd : d ≤ m) : Cart m (fun _ => F.page (m-d) Q) :=
  Cart.ofReel ((F.old Q).delay d) hd

end

/-- Sitewise operation labels at stage m. -/
abbrev Route (n : ℕ) (X : Track F) := Σ j : F.J, Lane F n (X j)

variable {X : Track F} {n : ℕ} {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]

def route :
    (Route n X → ComplexGL Q) →* FourierGates (fun j => X j ◇ F.page n Q) where
  toFun g j := mail (fun t => g ⟨j,t⟩)
  map_one' := funext fun _ => map_one _
  map_mul' g h := funext fun j => map_mul _ (fun t => g ⟨j,t⟩) (fun t => h ⟨j,t⟩)

/-- One-site gate, conditional. -/
def drive (F : ThermalInput) (n : ℕ) {L : Type} [Finite L] [Nonempty L] :
    (L → ComplexGL Q) →* FourierGates (fun _ => F.page n L ◇ F.page n Q) :=
  route.comp {
    toFun := fun g t => g (t.2.2.1 t.2.2.2)
    map_one' := rfl
    map_mul' := fun _ _ => rfl }

def FourierGates.both {Y : Track F} (g : FourierGates X) (h : FourierGates Y) :
    FourierGates (fun j => X j ◇ Y j) :=
  fun j => (g j).par (h j)

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
