module

public import OAI.RingTheory.Langlands.LocalizationNC
public import OAI.NumberTheory.Langlands.FundamentalCurve.TropBasic
public import Mathlib.Algebra.Order.Hom.Monoid
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Metered readings and positive functionals

This API spans Papers 2 and 3. A meter is the rationality predicate and height on
an operator algebra. A reading on a commutative algebra is a sequence of operator
actions together with positive weights. We use only readings for which each element
has rational action of bounded relative height (height divided by weight). A reading
has a local ring obtained by inverting the elements acting by units throughout.
("Local" for the reading; not in the commutative algebra sense.)

The key law on meters, for a given fee (typically height itself, or transverse height),
is the existence of a positive linear functional on tropical terms for each reading.
It must price unit pencils by the stable relative fee, defined using an ultrafilter
across the sequence and then stabilizing along dyadic powers. This determines the
functional uniquely when the algebra has many units. For nice meters, local rings
always have many units; we thus obtain canonical functionals by restricting from there.

Here we give the definitions; theory and applications will follow separately.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Filter Topology

/-- Meter on an operator algebra over k. -/
structure Meter (k L : Type) [Field k] [Ring L] [Algebra k L] where
  rat : L → Prop
  height : L → ℝ

/-- Data of a reading. -/
@[ext]
structure Reading (k L B : Type) [Field k] [Ring L] [Algebra k L]
    [CommRing B] [Algebra k B] where
  weight : ℕ → ℝ
  eval : ℕ → (B →ₐ[k] L)

variable {k L B C : Type} [Field k] [Ring L] [Algebra k L]
  [CommRing B] [CommRing C] [Algebra k B] [Algebra k C]

namespace Reading

open RingTheory.Langlands

variable (r : Reading k L B)

/-- Good reading for the meter. -/
structure OK (m : Meter k L) : Prop where
  pos (n) : 0 < r.weight n
  rat (n b) : m.rat (r.eval n b)
  bound (b) : ∃ c : ℝ, ∀ n, m.height (r.eval n b) ≤ c * r.weight n

/-- Restrict along an algebra map. -/
def comp (f : C →ₐ[k] B) : Reading k L C where
  weight := r.weight
  eval n := (r.eval n).comp f

/-- Constant reading. -/
def fixed (f : B →ₐ[k] L) : Reading k L B where
  weight _ := 1
  eval _ := f

/-- Denominators acting by units throughout. -/
def denom : Submonoid B where
  carrier := {b | ∀ n, IsUnit (r.eval n b)}
  one_mem' n := by rw [map_one]; exact isUnit_one
  mul_mem' hx hy n := by rw [map_mul]; exact (hx n).mul (hy n)

/-- Local coefficient ring of a reading. -/
abbrev Local := Localization r.denom

/-- Pass to local coefficients. -/
abbrev inc : B →ₐ[k] r.Local := Algebra.algHom k _ _

/-- Lift to local coefficients. -/
def localize : Reading k L r.Local where
  weight := r.weight
  eval n := LocalizationNC.liftAlgHom _ (f := r.eval n) (fun x : r.denom ↦ x.2 n)

/-- The ordinary ultralimit, junk on unbounded sequences escaping every compact. -/
def ultralim (x : ℕ → ℝ) : ℝ :=
  limUnder (hyperfilter ℕ) x

/-- Ultralimit of relative fees. -/
def cost (fee : L → ℝ) (b : B) : ℝ :=
  ultralim fun n => fee (r.eval n b) / r.weight n

/-- Dyadic prices. -/
def dyadic (fee : L → ℝ) (b : B) (j : ℕ) : ℝ :=
  r.cost fee (b ^ (2 ^ j)) / 2 ^ j

/-- A positive functional prices unit pencils by stable cost. -/
def Prices (fee : L → ℝ) (a : Trop k B →+o ℝ) : Prop :=
  ∀ (b : B), IsUnit b → Tendsto (r.dyadic fee b) atTop (𝓝 (a (Trop.pair k b)))

open Classical in
/-- Choice of a pricing functional, if any. -/
def aPrice (fee : L → ℝ) : Trop k B →+o ℝ :=
  if h : ∃ a, r.Prices fee a then h.choose else 0

/-- Pricing functional by restriction from the local ring. Defaults to zero when no
pricing functional exists there. -/
def beta (fee : L → ℝ) : Trop k B →+o ℝ :=
  (r.localize.aPrice fee).comp
    { (Trop.map r.inc).toAddMonoidHom with monotone' := Trop.map_mono _ }

end Reading

namespace Meter

variable (m : Meter k L)

/-- Uncountable-field and elementary meter axioms. -/
class Regular : Prop where
  uncountable : Uncountable k
  rat_mul {x y} : m.rat x → m.rat y → m.rat (x * y)
  rat_inv (x : Lˣ) : m.rat x → m.rat (x⁻¹ : Lˣ)
  height_nonneg {x} : m.rat x → 0 ≤ m.height x
  height_mul {x y} :
    m.rat x → m.rat y → m.height (x * y) ≤ m.height x + m.height y
  height_inv (x : Lˣ) : m.rat x → m.height (x⁻¹ : Lˣ) = m.height x
  primitive {B : Type} [CommRing B] [Algebra k B]
    (f : B →ₐ[k] L) (hr : ∀ b, m.rat (f b))
    (n : ℕ) (u : Fin n → B) (hu : Ideal.span (Set.range u) = ⊤) :
    {c : k | ¬ IsUnit (f (∑ i, c ^ i.val • u i))}.Countable

/-- Meter carries the given fee. -/
class Carries (fee : L → ℝ) : Prop where
  nonneg {x} : m.rat x → 0 ≤ fee x
  le {x} : m.rat x → fee x ≤ m.height x
  mul {x y} : m.rat x → m.rat y → fee (x * y) ≤ fee x + fee y
  exists_price {B : Type} [CommRing B] [Algebra k B] (r : Reading k L B) :
    r.OK m → ∃ a, r.Prices fee a

end Meter
end OAI.NumberTheory.Langlands.FundamentalCurve
