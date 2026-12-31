module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Deal
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Session
public import OAI.NumberTheory.Langlands.BiproDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Meet

/-!
# Pairing value in two booths

Run Pair sessions over increasingly fine partitions, tracking errors by actual
mask deficits at the booth atoms. To specify a value choose any refining
sequence along which these deficits tend to zero; it doesn't matter which, and
we can choose differently from one comparison to the next.

The register uses rightmost padding. A single coarser partition gives the same
value up to error controlled by these deficits (via a sequence starting there).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open Filter Topology
open scoped Ac

section
variable (S : Ac) [Tensor S]

/-- Register wire, to assemble all cells of a mask partition at once. -/
def reg (ι : Type) [Finite ι] : S := bipro (fun _ : ι => tUnit S)

variable {S} {ι : Type} [Finite ι]

def regProj (Y : S) (i : ι) : Mor (Y ⊗ₒ reg S ι) Y :=
  (Y ◁ₐ bipro.proj _ i) ≫ₐ (tRUnit Y).hom

def regIncl (Y : S) (i : ι) : Mor Y (Y ⊗ₒ reg S ι) :=
  (tRUnit Y).inv ≫ₐ (Y ◁ₐ bipro.incl (fun _ => tUnit S) i)

end

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {x : Hall S} {y : Hall S} {M : Type} [GeneralizedBooleanAlgebra M]

namespace Deal

variable (d : Deal x y M) {Ω : M}

def mask (i j) (p : Finpartition Ω) : Sb (x.wire i ⊗ₒ y.wire j ⊗ₒ reg S p.parts) :=
  meet fun a : p.parts => (x.wire i ◁ₐ regProj (y.wire j) a).pull (d.ker i j a)

def deficit (i : x.ix) (j : y.ix) (p : Finpartition Ω) : ℝ :=
  d.mass i j Ω - ∑ a ∈ p.parts, len S (d.ker i j a).quot

variable (g : Booth x) (h : Booth y)

def pad (p : Finpartition Ω) : Pad g.station h.station :=
  ⟨_, fun i j => d.mask (g.idx i) (h.idx j) p⟩

/-- Sum in both indices; booths in use have finite labels. -/
def error (p : Finpartition Ω) : ℝ :=
  ∑ᶠ i : g.Label, ∑ᶠ j : h.Label, d.deficit (g.idx i) (h.idx j) p

def Fine (π : ℕ → Finpartition Ω) : Prop :=
  Antitone π ∧ Tendsto (fun n => d.error g h (π n)) atTop (𝓝 0)

def mesh (Ω : M) : ℕ → Finpartition Ω := Classical.epsilon (d.Fine g h)

def session (bank : Bank S) (π : ℕ → Finpartition Ω) : Session g.station h.station where
  bank := bank
  pad n := d.pad g h (π n)
  err n := d.error g h (π n)

/-- Pairing value at the given booths and mask.

The bank doesn't enter the value at all (it constrains applicability,
not the value itself); here we set an arbitrary bank.
-/
def pair (χ : x.cat → ℝ) (ψ : y.cat → ℝ) (Ω : M) : ℝ :=
  (d.session g h (fun _ _ => False) (d.mesh g h Ω)).pair χ ψ

end Deal

/-- The Euler reading at an atom. We use this at atoms where for each input
only finitely many terms can contribute. -/
def Atom.euler {h : House S} (a : Atom h) (z : h.cat) : ℝ :=
  ∑ᶠ j : ℤ, (-1 : ℝ) ^ j * len h.coeff (obs a.view z j)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
