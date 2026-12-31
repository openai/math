module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lash
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Roll
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.NorthWind
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Squeeze

/-!
# Rigging a span

A state variable is a word of additional tokens; a step inserts
another such word. At each state two cells of bonafide ordinary
terms (the skiffs). Prices in the two chests are compared via
a span. The right leg is an isomorphism to negligible error.
Ask compatibility with passive one-column steps.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open CategoryTheory.Langlands

open Supply Filter Topology
open scoped Ac

variable {I : Type} {M : Machine I}

/-- A year-by-year denominator. -/
structure Tonnage (I : Type) where
  val : I → ℝ
  pos (i) : 0 < val i

def Tonnage.Zero (d : Tonnage I) (s : Station I) (f : I → ℝ) :=
  Tendsto (fun i => f i / d.val i) s.U.f (𝓝 0)

/-- Extensions fresh over an inventory. -/
structure SeaNow (s : Station I) (C : I → Tokens) (w : Qty) (Z : I → Tokens) : Prop
    extends Billow s w Z where
  fresh : ∀ᶠ i in s.U.f, Disjoint (C i) (Z i)

structure RigSkiff (M : Machine I) where
  idx : I → Fidx
  cargo (i) : (idx i) → Tokens
  ballast (i) : (idx i) → M.N i
  mark (i) : (idx i) → Marker

namespace RigSkiff

variable (a : RigSkiff M) (i : I)

def load (Z : Tokens) (j) := a.cargo i j ∪ Z

abbrev hold (Z : Tokens) := bipro fun j => M.V i (a.load i Z j) ⊗ₒ a.ballast i j

def box (Z : Tokens) : Chest (M.bench i)
    (fun j => M.V i (a.load i Z j)) (a.ballast i) (a.hold i Z) := .bp ..

def value {p : Lamps M} (P : Plate p) (Z : Tokens) : (p i).Cut (a.hold i Z) :=
  (a.box i Z).carry (p i) fun j => P.cut i (a.load i Z j)

def mass (s : Station I) :=
  ∑ j, (M.bench i).rank (a.ballast i j) * (s.s i).unit (a.mark i j)

def hoist {Y : I → Tokens} {E : Battery M} (f : StepOp Y E)
    (Z Z' : Tokens) :=
  ((a.box i Z).lash (E i)).send ((a.box i Z').lash (E i))
    (fun _ => f.act i _ _)

def hoisted (p : Lamps M)
    {Y : I → Tokens} {E : Battery M} (f : StepOp Y E)
    (Z Z' : Tokens) :=
  (p i).eval.map (a.hoist i f Z Z')

/-- Manifest for the journey. All base paths ordinary. -/
structure Out (s : Station I) (d : Tonnage I) (C : I → Tokens)
    (x : Qty) : Prop where
  bound : ∃ K, ∀ᶠ i in s.U.f, a.mass i s ≤ K * d.val i
  roll (W k) : Picks s.U (fun i j => (a.cargo i j, a.mark i j))
    (fun i => (W i,k i)) → OrdMark s x W k ∧
      (∀ᶠ i in s.U.f, W i ⊆ C i)

end RigSkiff

/-- Year-by-year span. -/
structure TrimRig (M : Machine I) where
  a : RigSkiff M
  b : RigSkiff M
  target (i) : Tokens → M.N i
  link (i Z) : Spat (M.bench i) (a.hold i Z) (b.hold i Z) (target i Z)

namespace TrimRig

variable (t : TrimRig M)

def tab {p : Lamps M} (P Q : Plate p) (i) (Z : Tokens) :=
  (t.link i Z).debt (p i) (t.a.value i P Z) (t.b.value i Q Z)

def Wins {p : Lamps M} (s : Station I) (d : Tonnage I)
    (Z : I → Tokens) (P Q : Plate p) :=
  d.Zero s fun i => t.tab P Q i (Z i)

/-- The sheaf condition: extension-step squares at battery spectators. -/
structure Ready (s : Station I) (p : Lamps M) (d : Tonnage I) (C : I → Tokens)
    (x y : Qty) : Prop where
  left : t.a.Out s d C x
  right : t.b.Out s d C y
  spare : RoleSpare s.U C
  slack {w Z} : SeaNow s C w Z → d.Zero s fun i => (t.link i (Z i)).slack (p i)
  kernel {w Z} : SeaNow s C w Z → d.Zero s fun i => (t.link i (Z i)).kernel (p i)
  step {w Z u Y} : SeaNow s C w Z → SeaNow s (fun i => C i ∪ Z i) u Y →
    ∀ {E} (f : StepOp Y E), ∀ᶠ i in s.U.f,
    Spat.Square ((t.link i (Z i)).lash (E i))
      ((t.link i (Z i ∪ Y i)).lash (E i)) (p i)
        (t.a.hoisted i p f _ _) (t.b.hoisted i p f _ _)

end TrimRig

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
