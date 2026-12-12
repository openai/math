module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Uniform
public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Layer

/-!
# Calculus for literal presentations: claim

* Exact total volumes (before normalization), coordinate flags.
* Interpretation and reach in the presentation lattice.
* Correctness of operations, literals, submodularity.

In conjunction with the ledger calculus for this lattice (OperatorBounds).
For instance, take any two families of presentations *as written*,
interpret their weight sequences, and compute that of their join.
These recover both volumes and the gap of the corresponding lattice
points. So this interpretation doesn't impose any additional
identifications beyond zero gap each way, and the lattice with
the stated complexity refers to actual presentations in it.

We also keep track of the small subclass. Tensor calculus itself
and polynomial array operations treated separately.

Includes modified code from other TensorArrays modules (signatures revamped
for these structures; see Tally, Setting, Fund, Literal, Shards, Feed and
their references).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays
open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice OAI.Analysis
open Matrix Filter Topology

/-- Generator of the output rows *ignoring* the equations.
Used to formulate switching (no equations in that case). -/
abbrev Tablet.bare {X : Type} (p : Tablet X) (s : p.clay.Ink) : Gen X :=
  p.clay.panel s p.output (p.surj.rows Sum.inr_injective)

namespace Promise

structure Prep : Prop where
  stacked {F K X Y : Type} [Field F] [Fintype Y]
    (R : Matrix K Y F) (S : Matrix X Y F) :
    Function.Surjective (fromRows R S).mulVec ↔
      Function.Surjective R.mulVec ∧ ∀ x, ∃ v, R *ᵥ v = 0 ∧ S *ᵥ v = x
  discard {K X : Type} [Fintype X] (R : Matrix K X ℂ) :
    ∃ (J : Type) (e : J ↪ K), Finite J ∧ Surj (R.submatrix e id) ∧
      ∀ v, R.submatrix e id *ᵥ v = 0 ↔ R *ᵥ v = 0

structure Weights (o : Wheel) (X : Type) [Fintype X] [DecidableEq X] (p : Tablet X)
    (a : p.clay.Ink) : Prop where
  congr (q : Tablet X) (hc : p.clay = q.clay) (he : HEq p.Sol q.Sol)
    (b : q.clay.Ink) (hab : HEq a b) :
    p.weight o a = q.weight o b
  perm (Y : Type) [Fintype Y] (e : X ≃ Y) :
    (p.reindex e).weight o a = p.weight o a
  act (M : Matrix X X ℂ) (h : Surj M) :
    (p.push M h).weight o a = p.weight o a + o.t * Real.log (o.v M.det)
  scalar (c hc) :
    (p.scale c hc).weight o a = p.weight o a + (o.t * Real.log (o.v c)) * Fintype.card X
  bare (h : IsEmpty p.K) : p.weight o a = o.total (p.bare a)
  flag (s : ℕ → Finset X) (hs : Monotone s)
    (h : s 0 = ∅) {n : ℕ} (g : s n = Finset.univ) :
    ∑ i ∈ Finset.range n, (p.layer (s := s i) (t := s (i+1) \ s i)
      Finset.disjoint_sdiff).weight o a = p.weight o a

structure Fixed : Prop where
  weights (o X) [Fintype X] [DecidableEq X] (p a) : Weights o X p a
  split (o : Wheel) {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (p : Tablet (X ⊕ Y)) (a) :
    p.head.weight o a + p.fiber.weight o a = p.weight o a
  single (o : Wheel) {X : Type} [Fintype X] (g : Gen X) (a) :
    (Tablet.single g).weight o a = o.total g
  scale_literal {X : Type} [Fintype X] [DecidableEq X]
    (p : Tablet X) (c hc d hd) (f : ValuationType) {L} (b : f.v c / f.v d ≤ L) :
    (p.scale c hc).Literal (p.scale d hd) 1 f L

variable {ι : Type}

structure Growth (m : ValuedScale ι) : Prop where
  tray {d X p} : Funded m d X p → (∀ i, (p i).Over m.K) → Tray m d X p
  covers {d X p} : Funded m d X p → Covers d X
  sum {d X Y p q} : Funded m d X p → Funded m d Y q →
    Funded m d (X.sum Y) (fun i => (p i).sum (q i))
  prod {d e c c'} : Budget m d c → Budget m e c' →
    Budget m (d*e) (fun i => (c i).prod (c' i))

variable (C : PriceSystem ι) (d : Bulk ι) (X : Frame ι)
  (p : ∀ i, Tablet (X i)) (t : Tray C.mood d X p)

structure Reach : Prop where
  strict_of_Tray : (t.lat C).Strict
  good_of_Tray : (∀ i, (p i).clay.Thin) → (t.lat C).Good
  dim : Cap C.U (fun i => X.dim i / d i)

variable [Hot]

structure Full : Prop where
  strict (x : AmbientLattice C d X) :
    x.Strict ↔ ∃ p, ∃ t : Tray C.mood d X p, t.lat C = x
  good (x : AmbientLattice C d X) :
    x.Good ↔ ∃ p, ∃ t : Tray C.mood d X p, (∀ i, (p i).clay.Thin) ∧ t.lat C = x
  strict_funded (h : Covers d X) (x : AmbientLattice C d X) :
    x.Strict ↔ ∃ p, ∃ t : Tray C.mood d X p,
      Funded C.mood d X p ∧ (∀ i, (p i).clay.Positive) ∧ t.lat C = x
  good_funded (h : Covers d X) (x : AmbientLattice C d X) :
    x.Good ↔ ∃ p, ∃ t : Tray C.mood d X p,
      Funded C.mood d X p ∧ (∀ i, (p i).clay.Thin) ∧ t.lat C = x

structure Semantics : Prop where
  pack {a} (h : FitsInk C.mood (fun i => (p i).clay) a) : (t.pack h).lat C = t.lat C
  weight (a) (h : FitsInk C.mood (fun i => (p i).clay) a) :
    vol (t.lat C) = trim C.U (fun i => (p i).weight (C.wheel i) (a i) / d i)
  same_sol {p'} (t' : Tray C.mood d X p')
    (h : ∀ᶠ i in C.U, (p i).clay = (p' i).clay ∧ HEq (p i).Sol (p' i).Sol) :
    t.lat C = t'.lat C
  bare (a) (h : FitsInk C.mood (fun i => (p i).clay) a)
    (e : ∀ i, IsEmpty (p i).K) :
    ∃ g : BoundedGenerator C.mood d X, (∀ i, g.gen i = (p i).bare (a i)) ∧ t.lat C = g.scroll.lat C
  literal {Y q} (u : Tray C.mood d Y q) {M : Mats Y X} {s : ℝ}
    (h : ∀ r, s < r → ∀ᶠ i in C.U, (p i).Literal (q i) (M i) C.fire (Real.exp (r / C.t i))) :
    (t.lat C).Arrow (shift (u.lat C) s) M
  le_literal {p'} (t' : Tray C.mood d X p')
    (h : ∀ r > 0, ∀ᶠ i in C.U, (p i).Literal (p' i) 1 C.fire (Real.exp (r / C.t i))) :
    t.lat C ≤ t'.lat C
  submodular (s u : ∀ i, Finset (X i)) :
    vol ((t.proj (fun i => s i ∪ u i)).lat C) + vol ((t.proj (fun i => s i ∩ u i)).lat C) ≤
      vol ((t.proj s).lat C) + vol ((t.proj u).lat C)

structure Operations : Prop where
  rescale {e} (s : C.Fits d e) :
    (t.rescale s).lat C = (t.lat C).rescale s
  push (Y M h k) : (t.push Y M h k).lat C = (t.lat C).push Y M h
  pull (Y M h k) : (t.pull Y M h k).lat C = (t.lat C).pull Y M h
  sum {Y q} (u : Tray C.mood d Y q) : (t.sum u).lat C = (t.lat C).sum (u.lat C)
  merge {Y q} (u : Tray C.mood d Y q) (M k) :
    (t.merge u M k).lat C = (t.lat C).merge (u.lat C) M
  guardAlong {Y q} (u : Tray C.mood d Y q) (M k) :
    (t.guardAlong u M k).lat C = (t.lat C).guardAlong (u.lat C) M
  join {p'} (t' : Tray C.mood d X p') : (t.join t').lat C = t.lat C ⊔ t'.lat C
  meet {p'} (t' : Tray C.mood d X p') : (t.meet t').lat C = t.lat C ⊓ t'.lat C
  shift (v : ι → ℂ) (h k) {s : ℝ}
    (hs : Tendsto (fun i => C.t i * Real.log (C.v (v i))) C.U (𝓝 s)) :
    (t.scale v h k).lat C = shift (t.lat C) s

structure Limit : Prop where
  reach (p : _) (t : _) : Reach C d X p t
  full : Full C d X
  semantics (p : _) (t : _) : Semantics C d X p t
  operations (p : _) (t : _) : Operations C d X p t
  fiber {Y : Frame ι} {p : _} (t : Tray C.mood d (Y.sum X) p) :
    t.fiber.lat C = (t.lat C).pull X _ (fun _ => .inr ..)
  single (g : BoundedGenerator C.mood d X) :
    (Tray.single g).lat C = g.scroll.lat C

end Promise

def TabletCalculus : Prop :=
  Hot ∧ Promise.Prep ∧ Promise.Fixed ∧
    (∀ (ι : Type) (m : ValuedScale ι), Promise.Growth m) ∧
    ∀ [Hot] (ι : Type) (C : PriceSystem ι) (d : Bulk ι) (X : Frame ι), Promise.Limit C d X

end OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays
