module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palet
public import OAI.NumberTheory.Langlands.LatticeModifications.Rotor
public import OAI.NumberTheory.Langlands.BiproDefs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Boards: multi-slot tests

For each axis independently, label columns and rows by bits in such a
way that each entry path traverses that axis only to step from 0 to 1.

`Board.pay`: insert a multiplier at each axis on an independent carrier,
and test on cuts, measuring the output modulo given cuts. All prices are
in **unscaled** lengths.

One-axis dominance in homogeneous pencils propagates to all these tests.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open scoped Ac

variable {N N' : Ac.{0}} [Tensor N] [Tensor N'] {C : Ac} [Abel C] [Measured C]
variable {α ι κ : Type}

namespace Palet

variable (G : Palet N C)
variable [Finite ι] {X : ι → N}

def block (A : ∀ i, G.Cut (X i)) : G.Cut (bipro X) :=
  letI := Fintype.ofFinite ι
  Finset.univ.sup fun i => G.map (bipro.incl X i) (A i)

def charge [Finite κ] {Z : κ → N} (A : ∀ i, G.Cut (X i))
    (f : ∀ k i, Mor (X i) (Z k)) (B : ∀ k, G.Cut (Z k)) : ℝ :=
  G.cost (G.block A) (bipro.matrix f) (G.block B)

end Palet

namespace Mirror

/-- Multipliers on a common carrier. -/
structure Mixer (Y : α → N) where
  C : N
  send (j : α) : Mor C (Y j ⊗ₒ C)

namespace Mixer
open RotorSet

variable {Y : α → N}

def last {A P : N} (w : Mor A (P ⊗ₒ A)) (B : N) :
    Mor (B ⊗ₒ A) (P ⊗ₒ (B ⊗ₒ A)) :=
  carry (pad w B) (tBraid A B)

/-- The axis can be separated to the last position. -/
def Split (r : Mixer Y) (j : α) (x : Spigot (Y j)) : Prop :=
  ∃ B, ∃ e : IsoA r.C (B ⊗ₒ x.carrier),
    Carries e.hom (r.send j) (last x.val B) ∧
    ∀ i, i ≠ j → ∃ w, Carries e.hom (r.send i) (pad w _)

/-- The mixer uses independent rank-one placements. -/
structure Runs (r : Mixer Y) (rank : N → ℝ) (x : ∀ j, Spigot (Y j)) : Prop where
  one : rank r.C = 1
  single : ∀ j, rank (x j).carrier = 1
  split : ∀ j, r.Split j (x j)

open Classical in
/-- Canonical placements on independent carriers (using `tensorBook`). -/
def make [Finite α] (x : ∀ j, Spigot (Y j)) : Mixer Y :=
  let R := RotorSet.make fun j => (x j).val
  letI := Fintype.ofFinite α
  ⟨R.book.v Finset.univ, R.turn Finset.univ⟩

end Mixer

/-- Entry of a board. -/
inductive BTrace (Y : α → N) : N → N → Type
  | zero {X Z} : BTrace Y X Z
  | const {X Z} (f : Mor X Z) : BTrace Y X Z
  | step {X Z} (j : α) (f : Mor (X ⊗ₒ Y j) Z) : BTrace Y X Z
  | sub {X Z} (f g : BTrace Y X Z) : BTrace Y X Z
  | seq {X V Z} : BTrace Y X V → BTrace Y V Z → BTrace Y X Z

namespace BTrace

variable {Y : α → N}

/-- Compatibility with labels for axis `j`. -/
def Fits (j : α) : {X Z : N} → BTrace Y X Z → Bool → Bool → Prop
  | _, _, .zero, _, _ => True
  | _, _, .const _, a, b => a = b
  | _, _, .step i _, a, b => (i = j ∧ a = false ∧ b = true) ∨ (i ≠ j ∧ a = b)
  | _, _, .sub f g, a, b => Fits j f a b ∧ Fits j g a b
  | _, _, .seq f g, a, b =>
    ∃ c, a ≤ c ∧ c ≤ b ∧ Fits j f a c ∧ Fits j g c b

def eval (r : Mixer Y) : {X Z : N} → BTrace Y X Z → Mor (X ⊗ₒ r.C) (Z ⊗ₒ r.C)
  | _, _, .zero => 0
  | _, _, .const f => f ▷ₐ r.C
  | _, _, .step j f => Palet.plug (r.send j) f
  | _, _, .sub f g => eval r f - eval r g
  | _, _, .seq f g => eval r f ≫ₐ eval r g

def map (F : TFun N N') :
    {X Z : N} → BTrace Y X Z → BTrace (fun j => F (Y j)) (F X) (F Z)
  | _, _, .zero => .zero
  | _, _, .const f => .const (F.map f)
  | _, _, .step j f => .step j ((F.mul ..).hom ≫ₐ F.map f)
  | _, _, .sub f g => .sub (map F f) (map F g)
  | _, _, .seq f g => .seq (map F f) (map F g)

end BTrace

/-- Matrix of multi-slot entries. -/
structure Board (Y : α → N) (X : ι → N) (Z : κ → N) where
  entry : ∀ k i, BTrace Y (X i) (Z k)

namespace Board

variable {Y : α → N} {X : ι → N} {Z : κ → N}
variable (b : Board Y X Z)

def Valid : Prop :=
  ∀ j, ∃ (a : ι → Bool) (z : κ → Bool), ∀ k i, (b.entry k i).Fits j (a i) (z k)

def map (F : TFun N N') :
    Board (fun j => F (Y j)) (fun i => F (X i)) (fun k => F (Z k)) :=
  ⟨fun k i => (b.entry k i).map F⟩

variable [Finite ι] [Finite κ] (G : Palet N C)

def test (A : ∀ i, G.Cut (X i)) (B : ∀ k, G.Cut (Z k)) (r : Mixer Y) :=
  G.charge (fun i => G.wr (A i) r.C) (fun k i => (b.entry k i).eval r)
    (fun k => G.wr (B k) r.C)

/-- Price on independent placements. -/
def pay [Finite α] (A : ∀ i, G.Cut (X i)) (B : ∀ k, G.Cut (Z k)) (x : ∀ j, Spigot (Y j)) :=
  b.test G A B (.make x)

end Board

/-- Multi-slot dominance kit. -/
class BoardKit : Prop where
  make_runs {N : Ac.{0}} [Tensor N] {rank : N → ℝ}
    (h : Spigot.IsRank rank) (hu : rank (tUnit N) = 1)
    {α : Type} [Finite α] {Y : α → N} {x : ∀ j, Spigot (Y j)}
    (hx : ∀ j, rank (x j).carrier = 1) :
    (Mixer.make x).Runs rank x
  test_le {N C : Ac.{0}} [Tensor N] [Abel C] [Measured C] {G : Palet N C}
    {α ι κ : Type} [Finite α] [Finite ι] [Finite κ]
    {Y : α → N} {X : ι → N} {Z : κ → N}
    {x x' : ∀ j, Spigot (Y j)} {r r' : Mixer Y}
    {b : Board Y X Z} (hb : b.Valid)
    (hx : r.Runs G.rank x) (hx' : r'.Runs G.rank x')
    (h : ∀ j, G.Beats (x j) (x' j))
    (A : ∀ i, G.Cut (X i)) (B : ∀ k, G.Cut (Z k)) :
    b.test G A B r' ≤ b.test G A B r

end Mirror
end OAI.NumberTheory.Langlands.LatticeModifications
