module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Schedule
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rail
public import OAI.NumberTheory.Langlands.LatticeModifications.CubeBoard
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Press

/-!
# Button program for making rails

* Work along one fixed width ray. Optional marking of each chip;
  important for charged increments.
* Button menu: at each year and refinement, a predicate selecting
  permitted spigots on each chip.
* Machine with several masks? The inventory can be allowed to mint
  many buttons for one chip, keyed by a mask or a bundle of masks.

Two requirements (per inventory, for slow enough refinements):
* `Stock`: can mint.
* `Honors`: any slice is good. Stated in terms of Mixer.Runs and
  twisted powers of the allowed spigots, insulating the analysis from
  the concrete rail recipes.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace PIT

open Supply Mirror
open scoped Ac
variable {I D : Type} {M : Machine I}

/-- Bundle selectors for masks. -/
structure Switchboard (M : Machine I) where
  mode : I → Type
  [finite : ∀ i, Finite (mode i)]
  select : ∀ i, M.Mask i → mode i

attribute [instance] Switchboard.finite

@[instance_reducible]
def Switchboard.single (M : Machine I) : Switchboard M where
  mode _ := Unit
  select _ _ := ()

@[instance_reducible]
def Switchboard.multi (M : Machine I) : Switchboard M where
  mode := M.Mask
  select _ := id

/-- Axis program. -/
structure Forge (M : Machine I) where
  n : ℕ
  x : Qty
  /-- Put markers of this batch on the chips? -/
  mark : Option ℕ := none
  net : Switchboard M := .single M
  allow (i : I) (k : ℕ) (d : net.mode i) : ButtonPass (M.R i)

namespace Forge

open Filter

/-- A reserve; slow caps may depend on this. -/
abbrev Reserve (s : Station I) (E : I → Tokens) :=
  Usage s.U s.K s.F (openLane I) E

structure Chip (x : Qty) (mark : Option ℕ)
    (K : Kit) (F : Face) (E : Tokens) (k : ℕ) (A : Tokens) : Prop where
  inside : A ⊆ E
  legal : A ⊆ K.tokens
  fits : A.Fits F
  plain : A.Plain
  width : A.width = mesh k • x
  steps : mark = none → A.Steps
  batch {b} : mark = some b →
    ∃ m : Marker, K.Marked A m ∧ m.For F ∧ m.addr.batch = b ∧ (A \ m.word).Steps
  cell {b} : mark = some b → ∃ a : Addr, a.batch = b ∧ ∀ t ∈ A, t.addr = a

variable (p : Forge M) (s : Station I) (g : Guard M)

/-- As a carried operation. -/
def toCar (i : I) {A} (v : (M.R i).Mover A) :
    Car (M.R i) (M.bench i).A (deg A) v.carrier v.carrier :=
  Car.mk ((M.bench i).F.map (v.val ≫ₐ (tBraid ..).hom))

def Valid (i : I) (k : ℕ) (d : p.net.mode i) {A} (v : (M.R i).Mover A) : Prop :=
  (M.bench i).rank v.carrier = 1 ∧ g.accepts i (toCar i v) ∧ p.allow i k d A v

def Stock (E : I → Tokens) (k : I → ℕ) : Prop :=
  ∀ᶠ i in s.U.f, ∀ d A, Chip p.x p.mark (s.K i) s.F (E i) (k i) A →
    ∃ v : (M.R i).Mover A, p.Valid g i (k i) d v

variable (E : I → Tokens) (k : I → ℕ)

/-- Atomic criterion. -/
def Atom (i : I) (d : p.net.mode i) : ButtonPass (M.R i) :=
  fun A v => Chip p.x p.mark (s.K i) s.F (E i) (k i) A ∧
    (M.bench i).rank v.carrier = 1 ∧ p.allow i (k i) d A v

open Cube

/-- Executes for all masks assigned the given mode. -/
def Enables (q : Motion M (p.n+1)) (d : ∀ i, p.net.mode i)
    {Y : Fin (p.n+1) → I → Tokens} (f : ∀ j, StepOp (Y j) (ped q)) :=
  ∀ᶠ i in s.U.f, ∀ a b (e : Edge a b),
    ∃ h : deg (Y e.step.choose i) = (q i).gain b - (q i).gain a,
      ∀ l, p.net.select i l = d i → (q i).act l e.le =
        ((Op.ofStep (f e.step.choose)).asCar i).regrade h

/-- Passive step column tuple as a mixer (one year). -/
def mixer {α : Type} {Y : α → I → Tokens} {P : Battery M} (f : ∀ j, StepOp (Y j) P)
    (i) : Mixer (fun j => (M.R i).v (deg (Y j i))) :=
  ⟨P i, fun j => (f j).val i⟩

def Runs (d : ∀ i, p.net.mode i) (t : ℚ)
    {α : Type} {Y : α → I → Tokens} {P : Battery M} (f : ∀ j, StepOp (Y j) P) :=
  ∀ᶠ i in s.U.f, ∃ v, (mixer f i).Runs (M.bench i).rank v ∧
    ∀ j, (p.Atom s E k i (d i)).Wreath (count (k i) t) _ (v j)

variable [AddCommGroup D] (θ : ℚ →+ Entry I D)

/-- Stronger: concrete syntax, before projecting the separate wreaths.
All installed sparks are minted (possibly in another mode). -/
def Presses (t : ℚ)
    {α : Type} {Y : α → I → Tokens} {P : Battery M} (f : ∀ j, StepOp (Y j) P) :=
  ∀ᶠ i in s.U.f,
    Pressed (fun _ A v => ∃ d, p.Atom s E k i d A v)
      (fun _ => count (k i) t) (mixer f i)

/-- A slice. Most criteria just use `Runs`. -/
def Slice (t : ℚ) (q : Motion M (p.n+1)) : Prop :=
  ∃ Y, Radii s q (θ t) Y ∧ Schedule.SetUp s (θ t) Y (ped q) ∧
    ∀ d : ∀ i, p.net.mode i, ∃ f : ∀ j, StepOp (Y j) (ped q),
      p.Enables s q d f ∧ p.Presses s E k t f ∧ p.Runs s E k d t f

/-- Axis describes an NN ray, literally at every year. -/
structure Axis : Prop where
  nonneg : 0 ≤ p.x
  supports : s.F.supports p.x
  width : (θ 1).width = p.x
  year : (θ 1).year = fun _ => p.x

/-- Property of refinements used on a ray. -/
def Slow (U : UFrame I) (P : (I → ℕ) → Prop) :=
  ∃ m, Tendsto m U.f atTop ∧ ∀ k,
    Tendsto k U.f atTop → k ≤ᶠ[U.f] m → P k

def Stocks :=
  ∀ E, Reserve s E → Slow s.U (p.Stock s g E)

def Honors (goal : ℚ → Motion M (p.n+1) → Prop) :=
  ∀ E, Reserve s E → Slow s.U fun k =>
    ∀ t, 0 < t → ∀ q, p.Slice s E k θ t q → goal t q

variable {ι : Type}

/-- Criterion for licensing grids. -/
structure Backs (e : Edict M D ι) : Prop where
  axis : p.Axis e.st θ
  honors : p.Honors e.st θ (fun t => e.motion (θ t))

def Early :=
  ∀ b, p.mark = some b → b < s.batch

end Forge
end PIT
end OAI.NumberTheory.Langlands.LatticeModifications
