module

public import OAI.NumberTheory.Transcendence.Compiler.Spec
public import OAI.NumberTheory.Transcendence.Compiler.Thin

/-!
# Slot compiler interface

A wrapper for the case of block-diagonal gates (labels and copies)
with tensor products of independent slots on each block. Poly state
and memory widths, as well as the number of sectors, are controlled
up to a slack factor. The wrapper takes care of
* packing, slot dimensions, rank and precision,
* costs for finite alphabets of terminal kernels,
* the numerical hypotheses of the underlying compiler.

The rules consume **single-slot** witnesses:
a good witness affirms the reading action on selected sectors, with
an error+rank guarantee in ideal coordinates;
a terminal witness gives an expansion with the same kernel over all
blocks and allows an error+rank deviation after state gauges;
bridges allow comparison to arbitrary new gates via state gauges.
Slots may be correlated (the same outer index picks one matrix for each
slot; the sample conditions are joint), but memories never mix between
slots.

Everything uses natural logs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Compiler

namespace Slots

open Tensor.Sensor MatrixApprox
open MumfordTate.L (layout)
open Fintype (card)

/-- Common parameters.
* `a`: slack, `A`: larger cost allowance;
* `k`: sample side scale;
* `m`: log allowance;
* `N`: number of idle labels required in the good criterion.
-/
structure Scale where
  a : ℝ
  A : ℝ
  k : ℕ
  m : ℝ
  N : ℕ

namespace Scale

variable (p : Scale)

/-- Parameter hypotheses for base width b, state width h, slot count s. -/
structure Valid (b h s : ℕ) : Prop where
  base_pos : 0 < b
  slot_pos : 0 < s
  base : (b : ℝ) ≤ p.a
  state : (h : ℝ) ≤ p.a
  slots : (s : ℝ) ≤ p.a
  plenty : 100 ≤ p.a
  allowance : Real.exp (p.a ^ 1000) ≤ p.A
  size : Real.exp (p.a ^ 1000) ≤ p.k
  length : (p.k : ℝ)^((b+h)*s+4) ≤ p.m
  idle_pos : 0 < p.N
  idle : (p.N : ℝ) ≤ Real.exp (p.a * p.m)

/-- Sector-control footprint of a single slot, with z sectors. -/
def mass (b h : ℕ) (z : ℝ) : ℝ :=
  z * (p.k : ℝ) ^ (b + 2*h)

/-- Rank allowance for a single slot. -/
def rank (b h : ℕ) (z : ℝ) : ℝ := p.mass b h z / p.A ^ 2

/-- Upper bound on total sector count. -/
def cap (b s : ℕ) : ℝ :=
  p.a * p.N * (p.k : ℝ) ^ (b*s)

/-- Rank unit on the packed gate. -/
def fee (b h s : ℕ) : ℝ :=
  p.N * (p.k : ℝ) ^ (2*(b+h)*s) / p.A

/-- Precision required in single slots for good criterion. -/
def target : ℝ := p.A ^ 2 * p.m

/-- Precision required for packed precision P at log scale v. -/
def prec (v P : ℝ) : ℝ := P + p.A * (p.m + v)

/-- The game format we use. -/
abbrev Arena := Game (p.A * p.m) p.A

/-! ## Single-slot hypotheses -/

/-- The state and memory widths fit. -/
structure Fits (b h : ℕ) (Y M Y' M' : Type)
    [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M'] : Prop where
  state : (card Y : ℝ) ≤ p.a * (p.k : ℝ)^h
  state' : (card Y' : ℝ) ≤ p.a * (p.k : ℝ)^h
  mem : (card M : ℝ) ≤ p.a * (p.k : ℝ)^(b+h)
  mem' : (card M' : ℝ) ≤ p.a * (p.k : ℝ)^(b+h)

/-- State and memory exponents. -/
structure Chart (B H Y M Y' M' : Type) where
  y : Y → H →₀ ℕ
  x : M → B ⊕ H →₀ ℕ
  y' : Y' → H →₀ ℕ
  x' : M' → B ⊕ H →₀ ℕ
  state : Spans (p.k - 1) y
  memory : Spans (p.k - 1) x
  degree : ∃ d : ℕ, (d : ℝ) ≤ p.a * p.k ∧ BoundedDeg d y' ∧ BoundedDeg d x'

section

variable {B H Z Y M Y' M' A C : Type}
  [Fintype B] [Fintype H] [Fintype Z]
  [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
  [Fintype A] [Fintype C]

/-- After state gauges, approximate an ideal gate reading on all the
required sectors. -/
def Ready (e : p.Chart B H Y M Y' M') (pick : Z → (B → ℂ) → Prop)
    (T : Matrix (C × M') (A × M) ℂ) : Prop :=
  ∃ (L : Matrix (Z × Y') C ℂ) (R : Matrix A (Z × Y) ℂ)
      (U : Matrix (Z × Y' × M') (Z × Y × M) ℂ),
    Near (p.rank (card B) (card H) (card Z)) (-p.target)
      (warp L R T) (layout U) ∧
    MatSmall (p.a * p.m) (layout U) ∧
    ∀ i w, pick i w → Reads U e.y' e.x' e.y e.x i w

/-- A small enough kernel. -/
structure Cheap (K : Kernel B (Y' × M') (Y × M)) : Prop where
  degree : ∃ d : ℕ, (d : ℝ) ≤ p.a * p.k ∧ K.LowDeg d
  alphabet : ∃ q : ℝ, (K.size : ℝ) ≤ Real.exp q ∧ 0 ≤ q ∧ q ^ 8 ≤ Real.log p.k

/-- Approximate a gate obtained from the terminal expansion. -/
def Ends (h : ℕ) (P : ℝ) (K : Kernel B (Y' × M') (Y × M))
    (w : Z → B → ℂ) (T : Matrix (C × M') (A × M) ℂ) : Prop :=
  ∃ (L : Matrix C (Z × Y') ℂ) (R : Matrix (Z × Y) A ℂ)
      (U : Matrix (Z × Y' × M') (Z × Y × M) ℂ),
    Expands w K U ∧
    Near (p.rank (card B) h (card Z)) (-P)
      T (warp L R (layout U))

/-- Dimension hypothesis used to pay for ranks when tensoring. -/
def Input (b h : ℕ) (z : ℝ) (A M : Type) [Fintype A] [Fintype M] : Prop :=
  (card (A × M) : ℝ) ≤ p.a ^ 2 * p.mass b h z

end

/-- The marked sectors attain rich samples on disjoint blocks. -/
def Rich {Z D : Type} [Fintype D] (pick : Z → (D → ℂ) → Prop) : Prop :=
  ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J)
    (f : I × J → Z) (w : I → J → D → ℂ),
    p.N ≤ card I ∧ Function.Injective f ∧
    (∀ i j, pick (f (i,j)) (w i j)) ∧
    (∀ i, Samples.Resolves (p.k - 1) p.m (w i)) ∧
    (∀ i j d, ‖w i j d‖ ≤ Real.exp (p.m / p.k))

/-! ## Conclusions and packing conventions -/

end Scale

/-- A slot approximates a state warp, including an absolute rank allowance. -/
def CloseFrom {F : Type} [NormedField F] {A M C M' A' C' : Type}
    [Fintype A] [Fintype M] [Fintype A'] [Fintype C']
    (r h : ℝ) (T : Matrix (C × M') (A × M) F)
    (U : Matrix (C' × M') (A' × M) F) : Prop :=
  ∃ L R, Near r h T (warp L R U)

/-- Approximate defeat (to be used in `Game.step` or `Game.step_poly`). -/
def Falters {l cost : ℝ} (g : Game l cost) {F : Type} [NormedField F] [CharZero F]
    {A M C M' : Type} [Fintype A] [Fintype M] [Fintype C] [Fintype M']
    (t r P : ℝ) (T : Matrix (C × M') (A × M) F) : Prop :=
  ∃ D, g.lost t r D ∧ MatSmall (-P) (T - D)

/-- Picked global sector if all slot sectors read. -/
def picks {X B S : Type} {Z : S → Type}
    (pick : X → ∀ i, Z i → (B → ℂ) → Prop) (z : X × (∀ i, Z i)) (w : B × S → ℂ) :
    Prop :=
  ∀ i, pick z.1 i (z.2 i) (fun b => w (b,i))

/-- Point of a global sector. -/
def points {X B S : Type} {Z : S → Type}
    (w : X → ∀ i, Z i → B → ℂ) (z : X × (∀ i, Z i)) (bs : B × S) : ℂ :=
  w z.1 bs.2 (z.2 bs.2) bs.1

/-! ## Single and multi selectors -/

structure Single (p : Scale) (B H : Type) [Fintype B] [Fintype H]
    (g : p.Arena) : Prop where
  good {X Z Y M Y' M' A C : Type}
      [Fintype X] [DecidableEq X] [Fintype Z]
      [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M'] [Fintype A] [Fintype C]
      {T : X → Matrix (C × M') (A × M) ℂ}
      {e : p.Chart B H Y M Y' M'}
      {pick : X → Z → (B → ℂ) → Prop}
      (fits : p.Fits (card B) (card H) Y M Y' M')
      (sectors : (card X : ℝ) * card Z ≤ p.cap (card B) 1)
      (ready : ∀ x, p.Ready e (pick x) (T x))
      (rich : p.Rich (fun z : X × Z => pick z.1 z.2)) :
      ¬ g.lost 0 (p.fee (card B) (card H) 1) (stack T)
  terminal {X Z Y M Y' M' A C : Type}
      [Fintype X] [DecidableEq X] [Fintype Z]
      [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M'] [Fintype A] [Fintype C]
      {T : X → Matrix (C × M') (A × M) ℂ}
      {P : ℝ}
      {K : Kernel B (Y' × M') (Y × M)}
      {w : X → Z → B → ℂ}
      (fits : p.Fits (card B) (card H) Y M Y' M')
      (sectors : (card X : ℝ) * card Z ≤ p.cap (card B) 1)
      (cheap : p.Cheap K)
      (ends : ∀ x, p.Ends (card H) P K (w x) (T x))
      (thin : Samples.Thin p.a p.k (fun z : X × Z => w z.1 z.2)) :
      Falters g 1 (4 * p.fee (card B) (card H) 1) P (stack T)

structure Multi (p : Scale) (B H S : Type)
    [Fintype B] [Fintype H] [Fintype S] [DecidableEq S] (g : p.Arena) :
    Prop where
  good {X Y M Y' M' : Type} {Z A C : S → Type}
      [Fintype X] [DecidableEq X] [∀ i, Fintype (Z i)]
      [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
      [∀ i, Fintype (A i)] [∀ i, Fintype (C i)]
      {T : X → ∀ i, Matrix (C i × M') (A i × M) ℂ}
      {e : p.Chart B H Y M Y' M'}
      {pick : X → ∀ i, Z i → (B → ℂ) → Prop}
      (fits : p.Fits (card B) (card H) Y M Y' M')
      (sectors : (card X : ℝ) * (∏ i, (card (Z i) : ℝ)) ≤ p.cap (card B) (card S))
      (ready : ∀ x i, p.Ready e (pick x i) (T x i))
      (rich : p.Rich (picks pick)) :
      ¬ g.lost 0 (p.fee (card B) (card H) (card S)) (mount T)
  terminal {X Y M Y' M' : Type} {Z A C : S → Type}
      [Fintype X] [DecidableEq X] [∀ i, Fintype (Z i)]
      [Fintype Y] [Fintype M] [Fintype Y'] [Fintype M']
      [∀ i, Fintype (A i)] [∀ i, Fintype (C i)]
      {T : X → ∀ i, Matrix (C i × M') (A i × M) ℂ}
      {v P : ℝ}
      {K : S → Kernel B (Y' × M') (Y × M)}
      {w : X → ∀ i, Z i → B → ℂ}
      (hv : 0 ≤ v) (hP : 0 ≤ P)
      (fits : p.Fits (card B) (card H) Y M Y' M')
      (sectors : (card X : ℝ) * (∏ i, (card (Z i) : ℝ)) ≤ p.cap (card B) (card S))
      (input : ∀ i, p.Input (card B) (card H) (card (Z i)) (A i) M)
      (cheap : ∀ i, p.Cheap (K i))
      (ends : ∀ x i, p.Ends (card H) (p.prec v P) (K i) (w x i) (T x i))
      (small : ∀ x i, MatSmall v (T x i))
      (thin : Samples.Thin p.a p.k (points w)) :
      Falters g 1 (4 * p.fee (card B) (card H) (card S)) P (mount T)
  bridge {F : Type} [NormedField F] [CharZero F]
      {X M M' : Type} {A C A' C' : S → Type}
      [Fintype X] [DecidableEq X]
      [Fintype M] [Fintype M']
      [∀ i, Fintype (A i)] [∀ i, Fintype (C i)]
      [∀ i, Fintype (A' i)] [∀ i, Fintype (C' i)]
      {T : X → ∀ i, Matrix (C i × M') (A i × M) F}
      {U : X → ∀ i, Matrix (C' i × M') (A' i × M) F}
      {z : S → ℝ} {v P ρ t r r' : ℝ}
      (hv : 0 ≤ v) (hP : 0 ≤ P) (hρ : 0 ≤ ρ) (hz : ∀ i, 0 ≤ z i)
      (sectors : (card X : ℝ) * (∏ i, z i) ≤ p.cap (card B) (card S))
      (input : ∀ i, p.Input (card B) (card H) (z i) (A i) M)
      (small : ∀ x i, MatSmall v (T x i))
      (localStep : ∀ x i, CloseFrom (ρ * p.rank (card B) (card H) (z i))
        (-p.prec v P) (T x i) (U x i))
      (cost : r + ρ * p.fee (card B) (card H) (card S) ≤ r')
      (loss : g.lost t r' (mount U)) :
      Falters g t r P (mount T)

/-- Slot compiler. -/
class PackingPrinciple : Prop where
  single (p : Scale) (B H : Type) [Fintype B] [Fintype H] :
    p.Valid (card B) (card H) 1 → ∃ g, Single p B H g
  multi (p : Scale) (B H S : Type)
      [Fintype B] [Fintype H] [Fintype S] [DecidableEq S] :
    p.Valid (card B) (card H) (card S) → ∃ g, Multi p B H S g

end Slots

end OAI.NumberTheory.Transcendence.Compiler
