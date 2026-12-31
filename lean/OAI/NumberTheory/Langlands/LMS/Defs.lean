module

public import OAI.NumberTheory.Langlands.Row.RowIso
public import OAI.NumberTheory.Langlands.BTDefs
public import OAI.Geometry.Langlands.BTCone.ConeDefs

/-!
# Local metric systems

See Paper 1 realization Q, Paper 7 wave-gaussian G1.

We use probability units throughout (unless specified).
The total-units valuation of `x` in row `A` is `A.dim * rk x`.
We use two simple axioms (`sum_interval`, `gap_shear`) in place of
universal linear identities on scalar windows; the latter are recovered
via the window representation theorem. Metric completeness corresponds
to working on the full "tight" part in the manuscripts.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands

universe u

/-- A local metric system. Use `S : LMS C` and points `x : S A` for `A : Row C`.

The variant `LMS C false` drops completeness and the CAT(0) assumption,
as a convenience for constructing systems by completion.
-/
structure LMS (C : Ac.{u}) [Tensor C] [Rows C] (tight : Bool := true) where
  Pt : Row C → Type u
  [zero {A} : Zero (Pt A)]
  [metric {A} : MetricSpace (Pt A)]
  [lattice {A} : Lattice (Pt A)]
  [ranked {A} : Ranked (Pt A)]
  [bt {A} : BT (Pt A)]
  [btMetric {A} : BTMetric (Pt A)]
  complete : tight → ∀ A, CompleteSpace (Pt A)
  cat : tight → ∀ A, CAT0 (Pt A)
  mass (A) : BT.mass (Pt A) = 1
  rk_zero (A) : rk (0 : Pt A) = 0
  act {A B} : Row.Iso A B → Pt A → Pt B
  sum {A B} (h : Row.Same A B) : Pt A → Pt B → Pt h.sum
  mul {A B} : Pt A → Pt B → Pt (A * B)
  -- Coherence
  act_refl {A} (x : Pt A) : act (.refl A) x = x
  act_trans {A B D} (e : Row.Iso A B) (f : B.Iso D) (x : Pt A) :
    act (e.trans f) x = act f (act e x)
  act_zero {A B} (e : Row.Iso A B) : act e 0 = 0
  act_sum {A B D E} (e : Row.Iso A D) (f : Row.Iso B E) (h : A.Same B)
      (x : Pt A) (y : Pt B) :
    act (e.sum f h) (sum h x y) = sum (h.via e f) (act e x) (act f y)
  act_sumAssoc {A B D} (h : Row.Same A B) (k : B.Same D)
      (x : Pt A) (y : Pt B) (z : Pt D) :
    act (.sumAssoc h k) (sum (h.sumLeft k) (sum h x y) z) =
      sum (h.sumRight k) x (sum k y z)
  act_sumComm {A B} (h : Row.Same A B) (x : Pt A) (y : Pt B) :
    act (.sumComm h) (sum h x y) = sum h.symm y x
  sum_zero_zero {A B} (h : Row.Same A B) : sum h 0 0 = 0
  act_mul {A B D E} (e : Row.Iso A D) (f : Row.Iso B E)
      (x : Pt A) (y : Pt B) :
    act (e.mul f) (mul x y) = mul (act e x) (act f y)
  act_mulAssoc {A B D} (x : Pt A) (y : Pt B) (z : Pt D) :
    act (.mulAssoc ..) (mul (mul x y) z) = mul x (mul y z)
  act_mulComm {A B} (x : Pt A) (y : Pt B) :
    act (.mulComm ..) (mul x y) = mul y x
  act_oneMul {A} (x : Pt A) : act (.oneMul A) (mul 0 x) = x
  act_mulOne {A} (x : Pt A) : act (.mulOne A) (mul x 0) = x
  act_sumMul {A B D} (h : Row.Same A B) (x : Pt A) (y : Pt B) (z : Pt D) :
    act (.sumMul h D) (mul (sum h x y) z) = sum (h.mul .rfl) (mul x z) (mul y z)
  act_mulSum {A B D} (h : Row.Same B D) (x : Pt A) (y : Pt B) (z : Pt D) :
    act (.mulSum A h) (mul x (sum h y z)) =
      sum ((Row.Same.refl A).mul h) (mul x y) (mul x z)
  mul_zero_zero (A B) : mul (0 : Pt A) (0 : Pt B) = 0
  -- BT compatibility
  rk_act {A B} (e : Row.Iso A B) (x : Pt A) : rk (act e x) = rk x
  act_shift {A B} (e : Row.Iso A B) (x : Pt A) (t : ℝ) :
    act e (shift x t) = shift (act e x) t
  act_mono {A B} (e : Row.Iso A B) : Monotone (act e)
  rk_sum {A B} (h : Row.Same A B) (x : Pt A) (y : Pt B) :
    h.sum.dim * rk (sum h x y) = A.dim * rk x + B.dim * rk y
  sum_shift {A B} (h : Row.Same A B) (x : Pt A) (y : Pt B) (t : ℝ) :
    sum h (shift x t) (shift y t) = shift (sum h x y) t
  sum_sup {A B} (h : Row.Same A B) (x x' : Pt A) (y y' : Pt B) :
    sum h (x ⊔ x') (y ⊔ y') = sum h x y ⊔ sum h x' y'
  rk_mul {A B} (x : Pt A) (y : Pt B) :
    rk (mul x y) = rk x + rk y
  shift_mul {A B} (x : Pt A) (y : Pt B) (t : ℝ) :
    mul (shift x t) y = shift (mul x y) t
  mul_sup_left {A B} (x x' : Pt A) (y : Pt B) :
    mul (x ⊔ x') y = mul x y ⊔ mul x' y
  -- Window axioms
  sum_interval {A B} (h : Row.Same A B) {x x' : Pt A} {y : Pt B} {z} :
    sum h x y ≤ z → z ≤ sum h x' y → ∃ t, z = sum h t y
  gap_shear {A} (x y : Pt A) :
    2 * gap (act (.shear (.refl A) (aid _)) (sum .rfl x y)) (sum .rfl x y) = gap x y

namespace LMS

open Geometry.Langlands

attribute [instance] zero metric lattice ranked bt btMetric

variable {C : Ac} [Tensor C] [Rows C] {tight : Bool}

instance : CoeFun (LMS C tight) (fun _ => Row C → Type _) := ⟨Pt⟩

instance (S : LMS C) (A : Row C) : CompleteSpace (S A) := S.complete rfl A
instance (S : LMS C) (A : Row C) : CAT0 (S A) := S.cat rfl A

attribute [simp] mass rk_zero act_refl act_zero sum_zero_zero mul_zero_zero rk_act

/-- Generic (dilational) systems. -/
class Cone (S : LMS C) : Prop where
  btc (A : Row C) : BTCone (S A)

attribute [instance] Cone.btc

end LMS
end OAI.NumberTheory.Langlands
