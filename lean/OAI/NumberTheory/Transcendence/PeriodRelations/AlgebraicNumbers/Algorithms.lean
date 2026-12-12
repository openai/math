module

public import OAI.NumberTheory.Transcendence.PeriodRelations.AlgebraicNumbers.Ring
public import OAI.NumberTheory.Transcendence.PeriodRelations.AlgebraicNumbers.Basic
public import OAI.NumberTheory.Transcendence.PeriodRelations.External.AlgebraicNumbers
public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Approximation
public import OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Iteration
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Defs

/-!
# API for polynomial time over algebraic numbers

`BasicArith`, ... through `Foundation` are
assembly nodes (interfaces). Users:

* Work under **`[Foundation]`** (not a direct instance; use assembly).
* The `pt` tactic will then have arithmetic on ℝ, ℂ, qbar, number fields.
* `Get z` for real/complex implies algebraic (partial representation).
  Also gives polynomial height and degree bounds (`Low z`), and `ap z`
  (for complex z). Conversely, `Recover.recognize` uses these.
* `Get K` for K : IntermediateField ℚ ℂ implies number field of polynomial
  degree (`SmallField K`) which alone gets you long sums/products,
  determinants inside K (`GoodField K`). Similar for ℝ etc via `Fits`.
* Can access a generator θ via `pt_obtain θ h := hK` for algorithm
  hypothesis hK on `Get K`. Or get a `PowerBasis ℚ K` via
  `pt_obtain b hb := FieldBasis.basis ℂ K`. Note the field itself
  (and AlgHom from it) does *not* have a compact representation.
* See also `Runs.alg`, `Runs.numberField`, `Runs.low_alg`, `Runs.small_nf`.
* This file is just for API foundations. Import further modules, e.g.
  for `pt` arithmetic convenience rules (even 0 notation),
  finset sums/products, LA.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.AlgebraicNumbers

open Polytime Polynomial IntermediateField Arith

/-- Ambient field presented as complex numbers: the code for x is
precisely one for its image in ℂ. E.g. ℂ, ℝ, qbar, and recursively any
`IntermediateField` thereof (with base ℚ). -/
class Fits (L : Type) [Field L] [CharZero L] [Algebra L ℂ] [PRep L] : Prop where
  get_eq (x : L) : Get x = Get (algebraMap L ℂ x)

instance : Fits ℂ := ⟨fun _ => rfl⟩
instance : Fits ℝ := ⟨fun _ => rfl⟩

instance {L : Type} [Field L] [CharZero L] [Algebra L ℂ] [PRep L] [Fits L]
    (K : IntermediateField ℚ L) : Fits K :=
  ⟨fun x => Fits.get_eq (x : L)⟩

scoped macro "ALLP_FITS " L:ident ", " A:term : term =>
  `(ALLP ($L:ident : Type) [Field $L] [CharZero $L] [Algebra $L ℂ]
    [PRep $L] [Fits $L], $A)

section
variable {L : Type} [Field L] [CharZero L] [Algebra L ℂ] [PRep L] [Fits L]
variable {e : Shape} {s : R e} {p : Prog e wₚ}

theorem alg_of_solves {z : L} {w} (h : (Get z).solves w) : IsAlgebraic ℚ z := by
  rw [Fits.get_eq] at h
  exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom ℚ L ℂ) (RingHom.injective _)).mp h.1

/-- Usage: `pt_intro (z, hz); have := hz.alg`. -/
theorem _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Runs.alg
    {z : L} (h : Runs _ _ s p (Get z)) : IsAlgebraic ℚ z :=
  alg_of_solves h.1

/-- Usage: `pt_intro (K, h); have := h.numberField`. -/
theorem _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Runs.numberField
    {K : IntermediateField ℚ L} (h : Runs _ _ s p (Get K)) : NumberField K := by
  obtain ⟨θ, rfl, hθ⟩ := h.1
  have := adjoin.finiteDimensional (alg_of_solves hθ).isIntegral
  exact {}
end

@[pt_rule]
theorem algebraMapPT : CanPT (ALLP_FITS L, ALLP_FITS M,
    ALLP [Algebra L M] [IsScalarTower L M ℂ], INPUTP z : L,
    Get (algebraMap L M z)) := by
  pt_intro L _ _ _ _ _ M _ _ _ _ _ _ _ (z, h)
  rw [Fits.get_eq, ← IsScalarTower.algebraMap_apply]
  rw [Fits.get_eq] at h
  pt

theorem ofImagePT : CanPT (ALLP_FITS L, ALLP z : L,
    Get (algebraMap L ℂ z) ⟶ₚ Get z) := by
  pt_intro L _ _ _ _ _ z h
  rw [Fits.get_eq]
  pt

@[pt_rule]
theorem ofRealPT : CanPT (INPUTP x : ℝ, Get (x : ℂ)) := by
  pt_intro (x, h)
  pt_change Get (x : ℂ) at h
  pt

@[pt_rule]
theorem valPT : CanPT (ALLP (k : Type*) (L : Type*) [Field k] [Field L]
    [Algebra k L] [PRep L] (K : IntermediateField k L),
    (INPUTP x : K, Get (x : L)) ∧ₚ
    (INPUTP x : L, ALLP h : x ∈ K, Get (⟨x,h⟩ : K))) := by
  pt_intro k L _ _ _ _ K
  pt_split
  · pt_intro (x, h)
    pt_change Get (x : L) at h
    pt
  · pt_intro x h
    pt_change Get x
    pt

/-- Algebraic with degree and absolute logarithmic height polynomially
bounded. Unlike `Get`, does not claim the element computable. -/
@[pt_atom]
def Low {L : Type*} [Field L] [CharZero L] (z : L) : PTask wₚ :=
  Ensure (IsAlgebraic ℚ z)
    (Little (minpoly ℚ z).natDegree ⋏ₚ Little ⌈height z⌉₊)

@[pt_rule 10]
theorem useLow : CanPT (ALLP (L : Type*) [Field L] [CharZero L] (z : L),
    Low z ⟶ₚ
    Ensure (IsAlgebraic ℚ z)
      (Little (minpoly ℚ z).natDegree ⋏ₚ Little ⌈height z⌉₊)) := by
  unfold Low
  pt

theorem _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Runs.low_alg
    {L : Type*} [Field L] [CharZero L] {z : L}
    {e : Shape} {s : R e} {p : Prog e wₚ}
    (h : Runs _ _ s p (Low z)) : IsAlgebraic ℚ z := h.1.1

theorem _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Polytime.Runs.small_nf
    {L : Type*} [Field L] [CharZero L] {K : IntermediateField ℚ L}
    {e : Shape} {s : R e} {p : Prog e wₚ}
    (h : Runs _ _ s p (SmallField K)) : NumberField K := h.1.1

/-! ## Core arithmetic and cost -/

class BasicArith : Prop where
  goodInt : CanPT (GoodRing ℤ)
  goodRat : CanPT (GoodField ℚ)
  goodZMod : CanPT (ALLP n, Bits n ⟶ₚ GoodRing (ZMod n))
  goodPrime : CanPT (ALLP (p : ℕ) [Fact p.Prime], Bits p ⟶ₚ GoodField (ZMod p))

attribute [pt_rule] BasicArith.goodInt BasicArith.goodRat BasicArith.goodZMod BasicArith.goodPrime

class AlgCost : Prop where
  /-- No uniformity for this field: just existence of codes. -/
  constant (L : Type) [Field L] [CharZero L] [Algebra L ℂ] [PRep L] [Fits L] (z : L) :
    IsAlgebraic ℚ z → CanPT (Get z)
  low : CanPT (ALLP_FITS L, INPUTP z : L, Low z)
  short : CanPT (ALLP_FITS L, ALLP z : L, Low z ⟶ₚ ShortP z)
  minPoly : CanPT (ALLP_FITS L, INPUTP z : L,
    Get (coeffList (minpoly ℚ z)) ∧ₚ
    Get (minpoly ℚ z).natDegree ∧ₚ
    (INPUTP i : ℕ, Get ((minpoly ℚ z).coeff i)))

attribute [pt_rule] AlgCost.minPoly
attribute [pt_rule 10] AlgCost.low AlgCost.short

@[pt_rule 5]
theorem compact_alg [AlgCost] : CanPT (ALLP_FITS L, CompactP L) := by
  pt_intro L _ _ _ _ _
  unfold CompactP
  pt

@[pt_rule]
theorem adjoinSimplePT : CanPT (ALLP (L : Type*) [Field L] [CharZero L] [PRep L],
    INPUTP z : L, Get ℚ⟮z⟯) := by
  pt_intro L _ _ _ z
  pt_use z
  · pt
  · rfl

@[pt_rule]
theorem smallField_adjoinSimple : CanPT (ALLP (L : Type*) [Field L] [CharZero L],
    ALLP z : L, Low z ⟶ₚ SmallField ℚ⟮z⟯) := by
  pt_intro L _ _ z h
  have hz := h.low_alg.isIntegral
  pt_split
  · rw [adjoin.finrank hz]
    pt
  · have := adjoin.finiteDimensional hz
    exact {}

@[pt_rule]
theorem finrankPT [AlgCost] : CanPT (ALLP_FITS L, INPUTP K : IntermediateField ℚ L,
    Get (Module.finrank ℚ K)) := by
  pt_intro L _ _ _ _ _ (K, h)
  pt_obtain θ hθ (g) := h
  rw [hθ, adjoin.finrank g.alg.isIntegral]
  pt

@[pt_rule 10]
theorem getSmallField [AlgCost] : CanPT (ALLP_FITS L, INPUTP K : IntermediateField ℚ L,
    SmallField K) := by
  pt_intro L _ _ _ _ _ (K, h)
  pt_obtain θ hθ := h
  rw [hθ]; pt

/-! ## Complex recognition and arithmetic -/

class Recover : Prop extends BasicArith, AlgCost where
  approx : CanPT (INPUTP z : ℂ, ap z)
  recognize : CanPT (ALLP z : ℂ, Low z ⟶ₚ ap z ⟶ₚ Get z)

attribute [pt_rule 5] Recover.approx

open scoped ComplexConjugate

class Numeric : Prop extends Recover where
  ops : CanPT (ALLP_FITS L, FieldOps L)
  /-- Extract rational. -/
  toRat : CanPT (ALLP_FITS L, ALLP q : ℚ, Get (q : L) ⟶ₚ Get q)
  make : CanPT (INPUTP x y : ℝ, Get (Complex.mk x y))
  complex : CanPT (INPUTP z : ℂ,
    Get z.re ∧ₚ Get z.im ∧ₚ Get (conj z))
  I : CanPT (Get Complex.I)
  real : CanPT (INPUTP x y : ℝ, Get (x ≤ y) ∧ₚ Get (x < y))
  separate : CanPT (INPUTP x y : ℝ, ALLP _ : x < y,
    FINDP q : ℚ, x < q ∧ (q : ℝ) < y)

attribute [pt_rule] Numeric.ops Numeric.make Numeric.complex Numeric.I Numeric.real

class LongArith : Prop extends Numeric where
  good : CanPT (ALLP_FITS L, ALLP K : IntermediateField ℚ L,
    SmallField K ⟶ₚ GoodField K)

attribute [pt_rule] LongArith.good

/-! ## Roots and boxes -/

open scoped Classical in
class RootFinder : Prop extends LongArith where
  rootsC : CanPT (ALLP K : IntermediateField ℚ ℂ, SmallField K ⟶ₚ
    ALLP (p : ℂ[X]) (_ : ∀ i, p.coeff i ∈ K),
    Get p.natDegree ⟶ₚ (INPUTP i : ℕ, Get (p.coeff i)) ⟶ₚ
    Get p.roots.toFinset)
  rootsR : CanPT (ALLP K : IntermediateField ℚ ℝ, SmallField K ⟶ₚ
    ALLP (p : ℝ[X]) (_ : ∀ i, p.coeff i ∈ K),
    Get p.natDegree ⟶ₚ (INPUTP i : ℕ, Get (p.coeff i)) ⟶ₚ
    Get p.roots.toFinset)
  iso : CanPT (INPUTP x : ℝ, FINDP b : ℚ × ℚ, ∀ y : ℝ,
    (aeval y (minpoly ℚ x) = 0 ∧ (b.1 : ℝ) < y ∧ y < b.2) ↔ y = x)
  encodeRoot : CanPT (INPUTP z : ℂ, External.root z)
  decodeRoot : CanPT (ALLP z : ℂ, External.root z ⟶ₚ Get z)
  sqrt : CanPT (INPUTP x : ℝ, Get (Real.sqrt x))
  norm : CanPT (INPUTP z : ℂ, Get ‖z‖)

attribute [pt_rule] RootFinder.encodeRoot RootFinder.sqrt RootFinder.norm

/-! ## Power bases -/

instance {L : Type*} [Field L] [CharZero L] [PRep L] :
    PRep (PowerBasis ℚ L) := ⟨fun b => Get b.gen⟩

instance {L : Type*} {M : Type*}
    [Field L] [CharZero L] [PRep L] [Field M] [CharZero M] [PRep M] :
    PRep (L →ₐ[ℚ] M) :=
  ⟨fun f => SOMEP b : PowerBasis ℚ L, Get (b, f b.gen)⟩

@[pt_rule]
theorem powerGenPT : CanPT (ALLP (L : Type*) [Field L] [CharZero L] [PRep L],
    INPUTP b : PowerBasis ℚ L, Get b.gen) := by
  pt_intro L _ _ _ (b, h)
  pt_change Get b.gen at h
  pt

@[pt_rule]
theorem powerDimPT [AlgCost] : CanPT (ALLP_FITS L, INPUTP b : PowerBasis ℚ L,
    Get b.dim) := by
  pt_intro L _ _ _ _ _ b
  rw [← b.natDegree_minpoly]
  pt

class FieldTest : Prop extends RootFinder where
  member : CanPT (ALLP_FITS L, INPUTP (K : IntermediateField ℚ L) (x : L),
    Get (x ∈ K))
  order : CanPT (ALLP_FITS L, INPUTP K E : IntermediateField ℚ L,
    Get (K ≤ E))
  eqP : CanPT (ALLP_FITS L, EqP (IntermediateField ℚ L))
  coords : CanPT (ALLP_FITS L, INPUTP (b : PowerBasis ℚ L) (x : L),
    Get (b.basis.equivFun x) ∧ₚ
    (INPUTP i : Fin b.dim, Get (b.basis.repr x i)))

attribute [pt_rule] FieldTest.member FieldTest.order FieldTest.eqP FieldTest.coords

class FieldBasis : Prop extends FieldTest where
  denom : CanPT (ALLP_FITS L, INPUTP x : L,
    FINDP d : ℤ, 0 < d ∧ IsIntegral ℤ ((d : L) * x))
  basis : CanPT (ALLP_FITS L, INPUTP K : IntermediateField ℚ L,
    FINDP b : PowerBasis ℚ K, IsIntegral ℤ b.gen)
  encodeCoord : CanPT (INPUTP θ z : ℂ, ALLP _ : z ∈ ℚ⟮θ⟯, External.coord θ z)
  decodeCoord : CanPT (INPUTP θ : ℂ, ALLP z : ℂ,
    External.coord θ z ⟶ₚ Get z)

attribute [pt_rule] FieldBasis.encodeCoord

class Embeddings : Prop extends FieldBasis where
  hom : CanPT (ALLP_FITS L, ALLP_FITS M,
    EqP (L →ₐ[ℚ] M) ∧ₚ
    (INPUTP (f : L →ₐ[ℚ] M) (x : L), Get (f x)))
  enumerate : CanPT (ALLP_FITS L, INPUTP K : IntermediateField ℚ L,
    EnumP (K →ₐ[ℚ] ℂ))

attribute [pt_rule] Embeddings.hom Embeddings.enumerate

/-! ## Constructing fields -/

class Foundation : Prop extends Embeddings where
  adjoin : CanPT (ALLP_FITS L, INPUTP s : Finset L,
    SmallField (IntermediateField.adjoin ℚ (s : Set L)) ⟶ₚ
    Get (IntermediateField.adjoin ℚ (s : Set L)))
  degreeTest : CanPT (ALLP_FITS L, INPUTP (s : Finset L) (d : ℕ),
    Get (Module.finrank ℚ (IntermediateField.adjoin ℚ (s : Set L)) ≤ d))
  bot : CanPT (ALLP_FITS L, Get (⊥ : IntermediateField ℚ L))
  join : CanPT (ALLP_FITS L, INPUTP K E : IntermediateField ℚ L,
    Get (K ⊔ E))

attribute [pt_rule] Foundation.degreeTest Foundation.bot Foundation.join

/-! ## Examples -/

section
variable [Foundation]

example : CanPT (INPUTP K : IntermediateField ℚ ℂ,
    INPUTP (σ : K →ₐ[ℚ] ℂ) (l : List K) (x : qbar),
    Get (Complex.mk ‖σ l.prod‖ (x : ℂ).re ∈ (K ⊔ ℚ⟮(x : ℂ)⟯))) := by
  pt

example : CanPT (INPUTP x : ℂ, INPUTP a : qbar,
    Low a ∧ₚ Get ((x + (conj (a : ℂ))).re ≤ ‖x‖) ∧ₚ Little ⌈height x⌉₊) := by pt

example : CanPT (INPUTP K : IntermediateField ℚ ℝ,
    EnumP (K →ₐ[ℚ] ℂ) ∧ₚ EqP K ∧ₚ GoodField K ∧ₚ
    (INPUTP (b : PowerBasis ℚ K) (x : K) (i : Fin b.dim),
      Get (b.basis.repr x i))) := by pt
end

end OAI.NumberTheory.Transcendence.PeriodRelations.AlgebraicNumbers
