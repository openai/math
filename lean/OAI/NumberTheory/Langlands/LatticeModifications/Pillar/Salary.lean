module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Tiles
public import OAI.NumberTheory.Langlands.LatticeModifications.CubeBoard
public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Positive KS stage

* `Cash`: scale for all costs (same through the cube), units also on price axis
  convention: Tick(height 1) costs mass.
* `Shelved`: positive prices on a wire over one frame.
* `Earn`: carried action of one axis at one edge, advancing all prices,
  monic on strips.
* `Session.Ready` on a `Tile`: an increment multiplier for each axis
  (unit insertion on comparison axes), that can be deformed if its
  prices are perturbed.
* `Session.Won`: raw KS differential cost bound, across **all** carriers
  built by independent mixing.
* `Kit`: every ready session is won. No commutation hypotheses.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pillar
open Cube Mirror Filter
open scoped Ac Topology

/-- We will use equivalence and order of cost sequences modulo zero in the limit. -/
def Smaller {I : Type} (U : UFrame I) (x y : I → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.f, x i ≤ y i + ε

/-- Positive scale (units cost = numerator raw length).
Use this to tune all prices by a constant through all vertices.
In inputs assumed eventually positive. -/
structure Cash {I : Type} (U : UFrame I) where
  unit : I → ℝ
  pos : ∀ᶠ i in U.f, 0 < unit i

namespace Cash
variable {I : Type} {U : UFrame I} (c : Cash U)

def pays (x : I → ℝ) (r : ℝ) : Prop :=
  Tendsto (fun i => x i / c.unit i) U.f (𝓝 r)

def min (r : ℝ) (x : I → ℝ) : Prop :=
  Smaller U (fun _ => r) (fun i => x i / c.unit i)

def max (r : ℝ) (x : I → ℝ) : Prop :=
  Smaller U (fun i => x i / c.unit i) (fun _ => r)

end Cash

/-- Bench with spectator cost calculus -/
structure Studio where
  N : Ac.{0}
  [tensor : Tensor N]
  C : Ac.{0}
  [abel : Abel C]
  [measured : Measured C]
  g : Palet N C
attribute [instance] Studio.tensor Studio.abel Studio.measured

universe u
variable {I : Type} {U : UFrame I} (H : I → Studio) (Y : Yard.{u})

abbrev Wire := ∀ i, (H i).N

abbrev Shelf (X : Wire H) := Y.Fee → ∀ i, (H i).g.Cut (X i)

variable (c : Cash U)

def drop {h : Studio} {X : h.N} (A B : h.g.Cut X) :=
  h.g.size (A ⊔ B) - h.g.size B

def loss {X : Wire H} (S : Shelf H Y X) (a b : Y.Fee) (i : I) :=
  @drop (H i) (X i) (S a i) (S b i)

/-- Law on one wire. -/
structure Shelved (z : Y.Shape) {X : Wire H} (S : Shelf H Y X) : Prop where
  anti : ∀ a b, Y.tick z a → Y.tick z b → a ≤ b →
    c.pays (loss H Y S b a) 0
  /-- Finite intersections (higher prices = smaller subobjects). -/
  cover : ∀ {n : ℕ} (_ : 0 < n) (a : Fin n → Y.Fee) (b : Y.Fee),
    (∀ j, Y.tick z (a j)) → Y.tick z b →
    (∀ x, ∃ j, b x ≤ a j x) →
    c.pays (fun i => @drop (H i) (X i)
      (Finset.univ.inf fun j => S (a j) i) (S b i)) 0
  strip : ∀ a w, 0 < w → Y.Paid z a w →
    c.pays (loss H Y S a (addC a w)) (w * Y.gross z)
  /-- Pledge on translated prices. -/
  tail : ∀ a W F r, 0 < W → Y.Room z a W → Y.tail z a W F r →
    ∀ ε : ℝ, 0 < ε →
    ∀ᶠ m : ℕ in atTop, ∀ k < m,
      let h := W / (m : ℝ)
      let b := addC a (k * h)
      Y.tick z (b + h • F) ∧ c.max (h * (r + ε)) (loss H Y S b (b + h • F))

abbrev Mover (P : Wire H) := ∀ i, Spigot (P i)

abbrev Link (X P Z : Wire H) := ∀ i, Mor (X i ⊗ₒ P i) (Z i)

section
variable {X P Z : Wire H} (x : Mover H P) (f : Link H X P Z) (z z' : Y.Shape)
  (S : Shelf H Y X) (T : Shelf H Y Z)

def test (a b : Y.Fee) (i : I) :=
  (H i).g.fee (x i) (S a i) (f i) (T b i)

/-- Horizontal earnings at every pair of linked prices. -/
structure Earn (e : Y.Note) : Prop where
  carry : ∀ a b, Y.leap e z z' (b - a) → Y.tick z a → Y.tick z' b →
    c.pays (test H Y x f S T a b) 0
  mono : ∀ a b w, Y.leap e z z' (b - a) →
    0 < w → Y.Paid z a w → Y.Paid z' b w →
    c.min (w * Y.gross z) (test H Y x f S T a (addC b w))

/-- For a comparison axis, test costs agree with doing nothing at the source.
Use with equal shapes and shelves and unit multiplier. -/
def Stays :=
  ∀ a b, Y.tick z a → Y.tick z b →
    c.pays (test H Y x f S T a b - loss H Y S a b) 0

def Works : Option Y.Note → Prop
 | some e => Earn H Y c x f z z' S T e
 | none => Stays H Y c x f z S T

end

variable {Y} {n : ℕ}

structure Session (T : Tile Y n) where
  P : Fin n → Wire H
  X : Vtx n → Wire H
  S : ∀ v, Shelf H Y (X v)
  x : ∀ j, Mover H (P j)
  f : ∀ s t j, Step s t j → Link H (X s) (P j) (X t)

namespace Session
variable {H} {T : Tile Y n} (A : Session H T)

def Job (j : Fin n) (x : Mover H (A.P j)) (e : Option Y.Note) : Prop :=
  ∀ s t (h : Step s t j), T.Has s →
    Works H Y c x (A.f s t j h) (T.z s) (T.z t) (A.S s) (A.S t) e

structure Ready : Prop where
  tile : T.Pairable
  shelf : ∀ s, T.Has s → Shelved H Y c (T.z s) (A.S s)
  rank : ∀ j, ∀ᶠ i in U.f, (H i).g.rank (A.x j i).carrier = 1
  job : ∀ j, A.Job c j (A.x j) (T.axis j)
  raises : ∀ j e, Y.Higher (T.axis j) e →
    ∃ x, (∀ᶠ i in U.f, (H i).g.Beats (A.x j i) (x i)) ∧ A.Job c j x e

abbrev Mixing := ∀ i, Mixer (fun j => A.P j i)

section
variable (r : A.Mixing)

def bed (i : I) (s : Vtx n) := A.X s i ⊗ₒ (r i).C

def lit (i : I) (s : Vtx n) (p : Y.Fee) : (H i).g.Cut (A.bed r i s) :=
  (H i).g.wr (A.S s p i) _

/-- Edge map, choice of axis immaterial since unique. -/
def edge (i : I) (s t : Vtx n) (e : Edge s t) : Mor (A.bed r i s) (A.bed r i t) :=
  Palet.plug ((r i).send _) (A.f s t _ e.step.choose_spec i)

/-- Differential price for one layer. -/
def price (k : ℕ) (p q : Vtx n → Y.Fee) (i : I) :=
  (H i).g.charge
    (fun s : Layer n k => A.lit r i s (p s))
    (fun t s => inc s.val t.val (A.edge r i _ _))
    (fun t : Layer n (k+1) => A.lit r i t (q t))
end

def Budget (r : A.Mixing) (k : ℕ) : Prop :=
  let d l := A.price r l T.a (fun s => addC (T.a s) T.W)
  c.min (∑ s : Layer n k, T.W * Y.gross (T.z s))
    (d k + if k = 0 then 0 else d (k-1))

/-- Session KS lower bound. With commuting squares, standard rank addition
gives equality and acyclicity in each allowed layer. -/
def Won : Prop :=
  ∀ r : A.Mixing, (∀ᶠ i in U.f, (r i).Runs (H i).g.rank (fun j => A.x j i)) →
    ∀ k, T.At k → A.Budget c r k

end Session

class Kit : Prop where
  won {I : Type} {U : UFrame I} {c : Cash U} {H : I → Studio}
    {Y : Yard.{u}} {n : ℕ} {T : Tile Y n} {A : Session H T} :
    A.Ready c → A.Won c

end OAI.NumberTheory.Langlands.LatticeModifications.Pillar
