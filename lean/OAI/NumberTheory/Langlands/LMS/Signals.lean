module

public import OAI.NumberTheory.Langlands.LMS.Test.TestScale

/-!
# Priced signals in concrete LMS

This is the input-side API for P7 Wave. A signal is a simultaneous
ray (only the nonnegative time part matters), with an upper bound on
its cost. Include a distinguished "star" head in the indexing,
playing the role of a generic comparison price. That concrete LMS
need not itself be a cone.

` Signals ` needs quotations closed under tensor including split
tests. It does **not** require centering, dilation closure,
row-isomorphism closure or direct sum closure. Ray time is not
normalized by speed.

The budget is in (pre-anchor-scaling) probability units of that LMS,
sign as in the paper (convex Busemann). Along with a domination
condition it involves comparing each signal with the split tests.
Both may be checked on scalar-centered pairs, since one can move
scalar shifts through the formulas.

`Beacon` supplies an anchor for the transverse step; only need sectors
for the signals one wants to retrieve in the output World.
-/

@[expose] public section

noncomputable section

open Filter

namespace OAI.NumberTheory.Langlands.LMS

variable {C : Ac} [Tensor C] [Rows C] {I : Type*}

abbrev Trace (L : I → LMS C) (A : Row C) :=
  ∀ i, ℝ → L i A

def Test.trace {A} (m : Test A) (L : I → LMS C) : Trace L A :=
  fun i t => (m.scale t).eval (L i)

variable {L : I → LMS C}

def Trace.b {A} (x : Trace L A) (i) (z : L i A) : ℝ :=
  limUnder atTop fun t : ℝ =>
    (dist z (x i t) ^ 2 - t ^ 2 * dist (x i 1) 0 ^ 2) / (2 * t)

/-- Families of signals. `base` is the star head. -/
structure Signals (n : I → ℝ) (L : I → LMS C) (base : I) where
  cap {A} : Trace L A → ℝ → Prop
  pure : (L base).Pure
  split {A} (m : Test A) : cap (m.trace L) 0
  tensor {A B} {x : Trace L A} {y : Trace L B} {c d} (hx : cap x c) (hy : cap y d) :
    cap (fun i t => (L i).mul (x i t) (y i t)) (c + d)
  start {A} {x : Trace L A} {c} (hx : cap x c) (i) : x i 0 = 0
  speed {A} {x : Trace L A} {c} (hx : cap x c) (i)
      {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (x i s) (x i t) = |s - t| * dist (x base 1) 0
  dominated {A} {x : Trace L A} {c} (hx : cap x c) (m : Test A) (i)
      {t : ℝ} (ht : 0 ≤ t) :
    dist (x i t) (m.eval (L i)) ≤ dist (x base t) (m.eval (L base))
  homogeneous {A} {x : Trace L A} {c} (hx : cap x c) (m : Test A)
      {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (x base (s * t)) ((m.scale s).eval (L base)) =
      s * dist (x base t) (m.eval (L base))
  budget {A} {x : Trace L A} {c} (hx : cap x c) (m : Test A) (s : Finset I) :
    ∃ s' : Finset I, s ⊆ s' ∧
      ∑ i ∈ s', n i * (x.b base (m.eval (L base)) - x.b i (m.eval (L i))) ≤ c

variable {n : I → ℝ} {base : I}

structure Beacon (q : Signals n L base) where
  trace (A) : Trace L A
  cap (A) : q.cap (trace A) 0
  zero (A) : rk (trace A base 1) = 0
  act {A B} (e : Row.Iso A B) (i) {t : ℝ} (ht : 0 ≤ t) :
    (L i).act e (trace A i t) = trace B i t
  sum {A B} (h : Row.Same A B) (i) {t : ℝ} (ht : 0 ≤ t) :
    trace h.sum i t = (L i).sum h (trace A i t) (trace B i t)
  mul (A B) (i) {t : ℝ} (ht : 0 ≤ t) :
    trace (A * B) i t = (L i).mul (trace A i t) (trace B i t)

namespace Beacon

variable {q : Signals n L base} (D : Beacon q) {A : Row C}

/-- Sector criterion requested of signals one wants to use after rebasing.
On the two rays all cross-distances scale homogeneously. -/
def Flat (x : Trace L A) : Prop :=
  ∀ (i) {s t r : ℝ}, 0 ≤ s → 0 ≤ t → 0 ≤ r →
    dist (x i (r * s)) (D.trace A i (r * t)) =
      r * dist (x i s) (D.trace A i t)

/-- Translation towards the anchor (asymptotic ray). -/
def flow (i) (x : L i A) (t : ℝ) : L i A :=
  letI : Nonempty (L i A) := ⟨x⟩
  limUnder atTop fun s : ℝ => interp x (D.trace A i s) (t / s)

end Beacon
end OAI.NumberTheory.Langlands.LMS
