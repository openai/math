module

public import OAI.NumberTheory.Transcendence.Exponential.Probe.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Single-prime displacement packet

Interface after eliminating the polynomial geometry. Only linear-algebraic facts
about reductions of the integer displacement maps `T` are used downstream.

Several primes will be packaged together by Chinese remaindering. At this stage
the fields `n,m,U,r,c` of the board are irrelevant.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Probe.Board

open scoped Matrix

variable (B : Board)

/-- Reduction of row transport, at any modulus (implicit). -/
def push {q : ℕ} (i : B.Island) (k : B.Slot) (v : B.W → ZMod q) : B.I i → ZMod q :=
  v ᵥ* (B.T i k).map (fun a => (a : ZMod q))

/-- Push on island A, restricted to rows supported in `F`. -/
def InF {q : ℕ} (F : Finset B.W) (k : B.Slot) (u : B.I none → ZMod q) : Prop :=
  ∃ v : B.W → ZMod q, (∀ w, w ∉ F → v w = 0) ∧ B.push none k v = u

/-- Linear and quadratic directions indexed by pad coordinates `x : M`.
`Γ` indexes places; `1` is the reference place.
-/
structure Packet (q : ℕ) (Γ : Type) [One Γ] where
  F : Finset B.W
  d : Γ → B.M → B.I none → ZMod q
  b : Γ → B.M → B.I none → ZMod q
  surj_A (k) (r : B.I none → ZMod q) : ∃ v, B.push none k v = r
  surj_B (k) (r : (i : Fin B.ib) → B.I (some i) → ZMod q) :
    ∃ v, ∀ i, B.push (some i) k v = r i
  zero_B (k) (v : B.W → ZMod q) : (∀ w, w ∉ F → v w = 0) → ∀ i, B.push (some i) k v = 0
  fill_A (k) (r : B.I none → ZMod q) :
    ∃ t : B.M → ZMod q, B.InF F k (r - ∑ x, t x • d 1 x)
  absorbed_A (k x) : B.InF F k (b 1 x)

/-- Success for a single prime and pad coordinate, at place `σ`: the linear
direction can be canceled by the quadratic direction modulo the F image.
This produces pair collisions by a reflection (`t ↔ a - t`) simultaneous
across all slots.
-/
def Packet.Good {B : Board} {q : ℕ} {Γ : Type} [One Γ] (P : B.Packet q Γ)
    (σ : Γ) (x : B.M) : Prop :=
  ∃ a : ZMod q, ∀ k, B.InF P.F k (P.d σ x + a • P.b σ x)

/-- Size rules at the packet stage (`C` fixed, `s` large). `d` and `d'` are
dimensions before and after slight enlargement. The F sizes will be `e*d'`. -/
structure Model (C e d d' : ℕ) : Prop where
  e_pos : 0 < e
  e_le : e ≤ C
  d_le : d ≤ d'
  d_gap : (d' - d) * B.s ^ 100 ≤ d
  b_low : B.s ^ 100000000 ≤ B.b
  b_high : B.b ≤ B.s ^ C
  L_eq : B.L = B.s ^ 100000000
  stride_low : 10 ^ 1000 ≤ B.stride
  stride_high : B.stride ≤ B.b
  ib_eq : B.ib = 2 * e
  card_M : Nat.card B.M = d
  card_W : Nat.card B.W = (2 * e ^ 2 + e) * d'
  card_A : Nat.card (B.I none) = (e + 1) * d
  card_B (i) : Nat.card (B.I (some i)) = e * d
  width : Nat.card B.W ≤ B.b
  T_le (i k w j) : |(B.T i k w j : ℝ)| ≤ Real.exp B.b

end OAI.NumberTheory.Transcendence.Exponential.Probe.Board
