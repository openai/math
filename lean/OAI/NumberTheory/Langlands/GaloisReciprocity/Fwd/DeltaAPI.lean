module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.DeltaProbe
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta.Schedule.Regular.Information

/-!
# Probe theory API

Local statement `Probe.Theory` about a probe and family of places.
Will be proved for valid probe `q`, horizon `U`, valid places on `U`, in
dense coherent arithmetic (see closure for exact assumptions).

Conventions:

* tape multiplier `t.mult`, width `t.width`, **total** ranks and lengths
  throughout;
* `q.schedule A` is the schedule, `(q.schedule A).cap` capacity;
  for a test `x` the main information function is
  `(q.schedule A).delta x`;
* high slots chosen by `q`, sampling over `U` using any low box `B` of
  **strict** fit;
* assume cheapness `t.ProbeCheap q` of the scalar high slot;
* payment for all tests (`t.Test q x`); efficiency (`t.Efficient q x`)
  pins capacity and information on slots, compatibly across widths.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd

open ArithmeticIntersections

variable {R : Arith} {L : ℝ} [LengthComplete R.G]

namespace SlotScalar

/-- Payment and slot estimates for one tape. -/
structure ProbeLaws (t : SlotScalar R L) (q : Probe L) (P : PrimePlaces R)
    (U : Set Nat.Primes) : Prop where
  reg : (q.schedule t.base).Regular
  density {x} : t.Test q x →
    Tendsto (fun i => rk (x i) / (q.high i).mass) q.flt (𝓝 (q.density x))
  density_high : q.density (t.highSlot q) = t.mult
  efficient_high : t.Efficient q (t.highSlot q)
  cap_le {x b} : t.Test q x → q.Affordable t.base x b → (q.schedule t.base).cap x ≤ b
  payment {x} : t.Test q x → ∀ {B : Box L}, B.mass < t.width →
    ∀ {v}, v ≤ t.slot B →
    ∃ r, Tendsto (fun i => q.overlap P U t.base B i (x i) v) q.flt (𝓝 r) ∧
      r ≤ (q.schedule t.base).delta x v
  le_cap {x} : t.Test q x → t.width * q.density x ≤ (q.schedule t.base).cap x
  le_slot {x} : t.Test q x → ∀ {B : Box L}, B.mass < t.width →
    B.mass * q.density x ≤ (q.schedule t.base).delta x (t.slot B)
  slot {x} : t.Efficient q x → ∀ {B : Box L}, B.mass < t.width →
    (q.schedule t.base).delta x (t.slot B) = B.mass * q.density x
  split {x} : t.Efficient q x → ∀ {B C}, Partners t.width B C →
    Delta.Split ((q.schedule t.base).delta x) (t.slot B) (t.slot C)

theorem ProbeLaws.cap {t : SlotScalar R L} {q : Probe L} {P : PrimePlaces R}
    {U : Set Nat.Primes} (h : t.ProbeLaws q P U) {x} (hx : t.Efficient q x) :
    (q.schedule t.base).cap x = t.width * q.density x :=
  le_antisymm (h.cap_le hx.test hx.affordable) (h.le_cap hx.test)

end SlotScalar

/-- Main API statement. -/
structure Probe.Theory (q : Probe L) (P : PrimePlaces R) (U : Set Nat.Primes) : Prop where
  laws {t : SlotScalar R L} : t.Valid P U → t.ProbeCheap q → t.ProbeLaws q P U
  /-- General width compatibility criterion: given matching tests, a cut
  `w` injected under the projection, and agreement of information on
  `w`, we have agreement on the whole interval below `w`.

  In particular one can check agreement on a slot via `laws.slot`.
  Use also if only some slots are compatible with the projection.
  -/
  projects {A A' : R.Bundle} : A.Neutral → A'.Neutral →
    ∀ {f : Mor A.gen A'.gen}, A.Integral A' f → f.Epic →
    ∀ {x x'}, (∀ᶠ i in q.flt, f.push (x i) = x' i) →
    ∀ {w}, rk (f.push w) = rk w →
    (q.schedule A).delta x w = (q.schedule A').delta x' (f.push w) →
    ∀ {v}, v ≤ w → (q.schedule A).delta x v = (q.schedule A').delta x' (f.push v)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd
