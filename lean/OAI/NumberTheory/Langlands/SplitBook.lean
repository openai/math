module

public import Mathlib.Algebra.Group.Idempotent
public import OAI.NumberTheory.Langlands.CAT0Defs

/-!
# Reading horizontal summands in a metric cone

A small algebraic package `SplitBook` for the calculations with passive flags
in Paper 7 (e.g. Sec. 8, and
Sec. 9).

The interface is **linear** in the Gram matrix of all signed directions. Thus
to verify a `SplitBook` in e.g. an ultralimit or a product we need only
consider pairs of points and real numbers. Once we know the space is a CAT(0)
cone we get the API on flat sums, trips etc.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands
/-- Regular (in the sense of von Neumann). -/
def VReg {R : Type*} [Mul R] (f : R) : Prop := ∃ g : R, f * g * f = f

/-- A family of signed directions (`pos`/`neg`) in `S`, indexed by regular
elements in a (possibly noncommutative) ring `R`. Only values on regular
elements count. Squared norm is a kind of rank.

For a ring of operators (`f * g = f ∘ g`), `pos f` depends only
on the "image" of `f` (the generated **right** ideal); `neg g` on the
"kernel" (the **left** ideal). Expect opposite directions when image
and kernel are complementary. -/
structure SplitBook (R S : Type*) [NonUnitalRing R] [Dist S] [Zero S] where
  pos : R → S
  neg : R → S
  rk : R → ℝ
  pos_norm : ∀ {f}, VReg f → dist (pos f) 0 ^ 2 = rk f
  neg_norm : ∀ {f}, VReg f → dist (neg f) 0 ^ 2 = rk f
  rk_add : ∀ {p q}, IsIdempotentElem p → IsIdempotentElem q →
    p * q = 0 → q * p = 0 → rk (p + q) = rk p + rk q
  dual_pair : ∀ {f g}, f * g * f = f → g * f * g = g →
    rk f + rk g + 2 * pairing (pos f) (neg g) = 0
  disj_pair : ∀ {f g}, VReg f → VReg g → g * f = 0 → 0 ≤ pairing (pos f) (neg g)
  pos_le_pair : ∀ {f g h}, VReg f → VReg g → VReg h →
    (∃ a, f * a = h) → (∃ b, g * b = h) → rk h ≤ pairing (pos f) (pos g)
  neg_le_pair : ∀ {f g h}, VReg f → VReg g → VReg h →
    (∃ a, a * f = h) → (∃ b, b * g = h) → rk h ≤ pairing (neg f) (neg g)

end OAI.NumberTheory.Langlands
