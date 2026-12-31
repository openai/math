module

public import OAI.NumberTheory.Langlands.Format
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Masks
public import OAI.NumberTheory.Langlands.IsCharge
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.AF.Scales

/-!
# Pairing stations and running programs

Core (single-node) interface for P4 §91.

* A `Base` fixes the category the charges are read on and a generating
  object as a functor of passive wires. It also fixes identifications
  when inserting battery factors. The same base can be used across grids.
* A `Station` equips that base with a positive test grid, explicit
  identifications on observations, etc.
* A `Run` backs a program with an internal coupling for use on many
  presentations at once. This includes numerical margins and uniform
  bounds so we can use it in a limit modulo negligible mass.
* A `Bank` gives error estimates for rectangular approximations.
  `Powered` says a given real charge has programs for countably many
  simultaneous requests to that bank.

Here the spectator category is typically the length ultraproduct of
the component coefficient categories; this means literal wires have
already been quotiented at this level.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

structure Base (S : Ac.{0}) [Tensor S] [Abel S] [Measured S] where
  cat : TriCat.{0}
  w : AF S cat.ac
  insert (B b : S) (h : len S B = 1) : IsoA (w (B ⊗ₒ b)) (w b)

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]


structure Station (b : Base S) (s : Format) where
  price : Price b.cat
  coeff : Ac.{0}
  [abel : Abel coeff]
  [measured : Measured coeff]
  screen : Screen s b.cat coeff
  real : AF S coeff
  wire : s.Label → S
  edge (t : s.Test) (k : ℕ) :
    Mor (wire (s.atTerm t k)) (wire (s.atTerm t (k+1)))
  compare (i) : AI ((tLeft (wire i)).seq real) (b.w.seq (screen.view i))

attribute [instance] Station.abel Station.measured

variable {b : Base S} {s : Format}

namespace Station

variable (x : Station b s)

abbrev layout : Layout S s := ⟨x.wire, x.edge, s.box⟩
abbrev grid := x.screen.grid
abbrev box := x.wire s.box
abbrev seed : Seed x.layout x.grid := ⟨b.w, x.real, x.compare⟩

def move (i) (B a : S) (h : len S B = 1) :
    IsoA (x.real (x.wire i ⊗ₒ B ⊗ₒ a)) (x.real (x.wire i ⊗ₒ a)) :=
  (x.seed.run i _).trans (((x.grid.eval i).iso (b.insert B a h)).trans
    (x.seed.run i a).symm)

structure Good : Prop where
  projects : x.screen.Projects x.price
  scale : x.real.Scales 1
  pos (a) : x.grid.Pos (b.w a)
  edge (a) (t : s.Test) (n : ℕ) :
    (x.seed.run _ a).hom ≫ₐ x.grid.edge (b.w a) t n =
    x.real.map (x.edge t n ▷ₐ a) ≫ₐ (x.seed.run _ a).hom
  insert i B a h (U : Sb (x.wire i ⊗ₒ a)) :
    (x.move i B a h).hom.push (x.real.sub (amp B U)) = x.real.sub U

end Station

section

variable {T E : Ac.{0}} [Tensor T] [Abel T]
variable {C : TriCat.{0}} {r : GridShape} {L : Layout T r} {G : Grid r C E}

/-- Coupling data. -/
structure Cable (a : Seed L G) (p : Program (L.wire L.box)) (H : Ac.{0}) where
  loc : AF E H
  raw : AF T H
  mu : AF C.ac H
  d : AT ((G.eval L.box).seq loc) mu
  bridge : AI
    ((((tLeft p.bat).seq (tLeft (L.wire L.box))).seq a.real).seq loc)
    ((tLeft p.wire).seq raw)

variable {a : Seed L G} {p : Program (L.wire L.box)}
variable {H : Ac.{0}} [Abel H]

namespace Cable

variable (c : Cable a p H)

def internalCut {v : T} (U : Sb (L.wire L.box ⊗ₒ v)) : Sb (c.raw (p.wire ⊗ₒ v)) :=
  (c.bridge.app v).hom.push ((a.real.seq c.loc).sub (amp p.bat U))

def literalCut {v : T} (U : Sb (L.wire L.box ⊗ₒ v)) : Sb (c.raw (p.wire ⊗ₒ v)) :=
  c.raw.sub ((tAssoc _ _ _).hom.pull ((tLeft p.bat).sub U))


def send (v : T) : Mor (c.raw (p.wire ⊗ₒ v)) (c.mu (a.w (p.bat ⊗ₒ v))) :=
  (c.bridge.app v).inv ≫ₐ c.loc.map (a.run L.box (p.bat ⊗ₒ v)).hom ≫ₐ c.d.app _

def Kernel : Prop :=
  ∀ v : T, (c.send v).ker = c.raw.sub ((tRight v).sub p.cut)

def score [Measured H] {v : T} (U : Sb (L.wire L.box ⊗ₒ v)) : ℝ :=
  (len H).sbDist (c.internalCut U) (c.literalCut U)

end Cable

end

/-- Finite sum of left-box hazards in the positive phase window.
Index positive cohomological degrees (negative phases). -/
def Station.loss (x : Station b s) (X : b.cat) : ℝ :=
  ∑ j ∈ Finset.range (s.depth + 2),
    len x.coeff (obs (x.grid.eval s.box) X (j+1))

structure Run (x : Station b s) where
  p : Program x.box
  env : Ac.{0}
  [abel : Abel env]
  [measured : Measured env]
  cable : Cable x.seed p env

attribute [instance] Run.abel Run.measured

namespace Run

variable {x : Station b s} (r : Run x)

abbrev score {v : S} (U : Sb (x.box ⊗ₒ v)) : ℝ := r.cable.score U


structure Sound (χ : b.cat → ℝ) : Prop where
  charge : IsCharge χ
  charge_bound (X : b.cat) : |χ X| ≤ 4 * x.price.mass X
  battery : len S r.p.bat = 1
  loc : r.cable.loc.Scales 1
  raw : r.cable.raw.Scales 1
  cohom : r.cable.mu.Cohom
  bound (X : b.cat) : len r.env (r.cable.mu (b.cat.pack X)) ≤ 4 * x.price.mass X
  value {X} : x.price.Icc (-1 / 8) (1 / 8) X →
    χ X = len r.env (r.cable.mu (b.cat.pack X))
  defect {X} : x.price.Icc (-1 / 8) (1 / 8) X →
    len r.env ((r.cable.d.app (b.cat.pack X)).range.quot) ≤ x.loss X
  kernel : r.cable.Kernel
  amplify {B v : S} (U : Sb (x.box ⊗ₒ v)) :
    len S B = 1 → r.score (amp B U) = r.score U

end Run

/-- Error budgets, typically from rectangular approximations. -/
abbrev Bank (S : Ac.{0}) [Tensor S] [Abel S] :=
  ∀ {X Y : S}, Sb (X ⊗ₒ Y) → ℝ → Prop

structure Ask (bank : Bank S) (X : S) where
  wire : S
  mask : Sb (X ⊗ₒ wire)
  error : ℝ
  credit : bank mask error


def Powered (bank : Bank S) (x : Station b s) (χ : b.cat → ℝ) : Prop :=
  ∀ (q : Set (Ask bank x.box)), q.Countable →
    ∃ r : Run x, r.Sound χ ∧ ∀ a ∈ q, r.score a.mask ≤ 2 * a.error

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
