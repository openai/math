module

public import OAI.NumberTheory.Langlands.LMS.Defs

/-!
# Solar maps, centering, split points

A **solar map** between local systems is a contraction preserving norm and basic
operations (origin, act, sum, tensor, shifts). Used primarily from generic to local.
We specify them at unit time — when the source is a cone, radial rays map to rays.

**Centering** is tested via the two-copy criterion of P7 wave-gaussian G1.
`Pure S` means every mean-zero point is centered.

**Split** points are those built by blocks, shifts, act from origins.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LMS

variable {C : Ac} [Tensor C] [Rows C] {t t' : Bool}

structure Solar (S : LMS C t) (T : LMS C t') where
  toFun {A} : S A → T A
  dist_le {A} (x y : S A) : dist (toFun x) (toFun y) ≤ dist x y
  dist_zero {A} (x : S A) : dist (toFun x) 0 = dist x 0
  map_shift {A} (x : S A) (r : ℝ) : toFun (shift x r) = shift (toFun x) r
  map_act {A B} (e : Row.Iso A B) (x : S A) : toFun (S.act e x) = T.act e (toFun x)
  map_sum {A B} (h : Row.Same A B) (x : S A) (y : S B) :
    toFun (S.sum h x y) = T.sum h (toFun x) (toFun y)
  map_mul {A B} (x : S A) (y : S B) : toFun (S.mul x y) = T.mul (toFun x) (toFun y)

instance {S : LMS C t} {T : LMS C t'} : CoeFun (Solar S T) (fun _ => ∀ {A}, S A → T A) :=
  ⟨Solar.toFun⟩

/-- Time-one notation for the Busemann charge: when `S` is a cone, this is minus
the Busemann function of the ray determined by `x`, based at zero. -/
noncomputable def Solar.J {S : LMS C t} {T : LMS C t'} (R : S.Solar T) {A}
    (x : S A) (z : T A) : ℝ :=
  Filter.limUnder Filter.atTop fun s : ℝ =>
    (s ^ 2 * dist x 0 ^ 2 - dist (R (dilate s x)) z ^ 2) / (2 * s)

variable (S : LMS C t)

def Centered {A} (x : S A) : Prop :=
  dist (S.mul x x) 0 ^ 2 = 2 * dist x 0 ^ 2

class Pure : Prop where
  centered {A} (x : S A) : rk x = 0 → S.Centered x

inductive Split : {A : Row C} → S A → Prop
  | zero (A) : Split (0 : S A)
  | shift {A} {x : S A} (hx : Split x) (r : ℝ) : Split (shift x r)
  | act {A B} {x : S A} (hx : Split x) (e : A.Iso B) : Split (S.act e x)
  | sum {A B} {x : S A} {y : S B} (hx : Split x) (hy : Split y) (h : A.Same B) :
      Split (S.sum h x y)

end OAI.NumberTheory.Langlands.LMS
