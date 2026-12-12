module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Cohomology
public import OAI.NumberTheory.Transcendence.Geo.Proj.Tautological
public import OAI.NumberTheory.Transcendence.PeriodRelations.Picard.Chern
public import OAI.NumberTheory.Transcendence.Geo.Cycle.Betti
public import OAI.NumberTheory.Transcendence.Geo.Betti.Dual
public import OAI.NumberTheory.Transcendence.Geo.Betti.Spaces
public import OAI.NumberTheory.Transcendence.Geo.Proj.General
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Distance to the Noether–Lefschetz locus (paper 2, thm:surfaces)

See `Equations`: Euclidean metric on ordinary coefficients; smooth surface
locus; convention on Hilbert sets.

We use the usual cohomological conventions on smooth projective surfaces:

* Projective degree of a curve by pairing its cycle class with c₁ of O(1).
* Néron–Severi lattice as the lattice of divisor classes in real cohomology
  (i.e. mod torsion). Picard number is its rank, and its absolute
  discriminant uses the intersection form on this lattice.
* h^(0,2) by the Hodge quotient by Fil¹.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry Filter CategoryTheory

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface

open Betti

variable (X : SchFT ℂ)

/-- Reduced irreducible curves on a surface X: codimension one points,
standing for their reduced closures. -/
structure Curve where
  pt : X.X
  codim : Order.coheight pt = (1 : ℕ)

def Curve.scheme {X} (C : Curve X) : SchFT ℂ :=
  X.redSub (TopologicalSpace.Closeds.closure {C.pt})

def Curve.IsSmooth {X} (C : Curve X) : Prop :=
  Smooth C.scheme.π

def Curve.cycle {X} (C : Curve X) : X.Cycles 1 :=
  SFT.Cycles.prime C.pt C.codim

/-- Cycle class: integral local-orientation convention, then pass to reals. -/
def Curve.cl {X} (C : Curve X) : H2 X :=
  extendH ℤ ℝ _ 2 (πH ℤ _ _ (C.cycle.bettiClass (RingHom.id ℂ) C.cycle.support))

/-- First Chern class, mapped to real Betti cohomology. -/
def chern (L : X.X.Line) : H2 X :=
  extendH ℤ ℝ _ 2 (X.c1 idC L)

/-- Intersection form on a smooth projective surface. -/
def pairing : H2 X →ₗ[ℝ] H2 X →ₗ[ℝ] ℝ :=
  (cup2 X).compr₂ (compactTrace ℝ (X.pt idC) 2)

/-- Néron–Severi lattice. -/
def NS : Submodule ℤ (H2 X) :=
  Submodule.span ℤ (Set.range Curve.cl)

/-- Picard number. -/
def picard : ℕ := Module.finrank ℤ (NS X)

/-- Has absolute Néron–Severi discriminant a. -/
def HasDisc (a : ℝ) : Prop :=
  ∃ b : Module.Basis (Fin (picard X)) ℤ (NS X),
    |Matrix.det (.of fun i j ↦ pairing X (b i) (b j))| = a

/-- Intersect a curve with a hyperplane given by coefficients a. We count
complex points, testing membership and vanishing on their supports. -/
def Curve.slice {X} (C : Curve X) {ι : Type} [Fintype ι]
    (f : X ⟶ PSpace.rel ι (Sp ℂ)) (a : ι → ℂ) : Set (X.pt idC) :=
  let s := ∑ i, X.π.spCoord (a i) * f.hom.rawMap (PSpace.relX _ i)
  {p | p.1.support ≤ C.pt ∧ ¬ IsUnit (s p.1.support)}

/-- Distances to S at scale t have infimum t^(-e+o(1)). -/
def Rate {ι E : Type} [Preorder ι] [MetricSpace E]
    (x : E) (t : ι → ℝ) (e : ℝ) (S : ι → Set E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop,
    (∀ y ∈ S m, t m ^ (-e - ε) ≤ dist y x) ∧
    ∃ y ∈ S m, dist y x ≤ t m ^ (-e + ε)

namespace Deg

variable (n : Deg)

/-- Hyperplane class h. -/
def hyperplane (s : n.Space) : H2 (n.X s) :=
  chern _ ((n.eqn s).ι.hom.lineMap (PSpace.relO1 _ _))

def degree {s : n.Space} (C : Curve (n.X s)) : ℝ :=
  pairing _ (n.hyperplane s) C.cl

/-- Primitive projection of a curve class. -/
def proj {s : n.Space} (C : Curve (n.X s)) : H2 (n.X s) :=
  C.cl - (n.degree C / n.d) • n.hyperplane s

/-- Primitive lattice (as usual modulo torsion). -/
def primitive (s : n.Space) : Submodule ℤ (H2 (n.X s)) :=
  lattice _ ⊓ (LinearMap.ker (pairing _ (n.hyperplane s))).restrictScalars ℤ

/-- Locus with one independent curve, smooth, degree exactly m. -/
def withSmooth (m : ℕ) : Set n.Space :=
  {s | n.Good s ∧ ∃ C : Curve (n.X s), C.IsSmooth ∧ n.degree C = m ∧ n.proj C ≠ 0}

/-- Likewise for any reduced irreducible curve, degree ≤ m. -/
def withCurve (m : ℕ) : Set n.Space :=
  {s | n.Good s ∧ ∃ C : Curve (n.X s), n.degree C ≤ m ∧ n.proj C ≠ 0}

/-- k independent smooth curves, Picard number 1+k. -/
def withSeveral (k m : ℕ) : Set n.Space :=
  {s | n.Good s ∧ picard (n.X s) = 1 + k ∧
    ∃ C : Fin k → Curve (n.X s),
      (∀ i, (C i).IsSmooth ∧ n.degree (C i) = m) ∧
      LinearIndependent ℝ (fun i ↦ n.proj (C i))}

/-- Picard number 1+k, absolute discriminant ≤ D. -/
def withDisc (k : ℕ) (D : ℝ) : Set n.Space :=
  {s | n.Good s ∧ picard (n.X s) = 1 + k ∧ ∃ a ≤ D, HasDisc (n.X s) a}

/-- Additionally recording some geometry used in the statement. -/
structure Facts (s : n.Space) : Prop where
  projective : IsProjective (n.X s).π
  smooth : Smooth (n.X s).π
  integral : IsIntegral (n.X s).X
  dim (x : (n.X s).X) : Order.height x + Order.coheight x = 2
  regular : BettiRegular ((n.X s).pt idC)
  compact : CompactSpace ((n.X s).pt idC)
  pureDim : Analytic.PureDim ((n.X s).pt idC) 2
  rank : Module.finrank ℤ (n.primitive s) = n.b
  genus : Module.finrank ℂ (_ ⧸ filOne (n.X s)) = n.p
  square : pairing _ (n.hyperplane s) (n.hyperplane s) = n.d
  slice (C : Curve (n.X s)) : ∀ᶠ a in generalCoefficients n.fmt.J ℂ,
    (C.slice (n.eqn s).ι a).Finite ∧ ((C.slice (n.eqn s).ι a).ncard : ℝ) = n.degree C
  hodge : NS (n.X s) = lattice _ ⊓ (hdg _).restrictScalars ℤ
  chern_image : (NS (n.X s) : Set _) = Set.range (chern (n.X s))
  kernel (x : cohom ℤ ((n.X s).pt idC) 2) :
    extendH ℤ ℝ _ 2 x = 0 ↔ ∃ m : ℤ, m ≠ 0 ∧ m • x = 0
  integral_pairing : ∀ x ∈ lattice _, ∀ y ∈ lattice _, ∃ z : ℤ, pairing (n.X s) x y = z
  lattice_basis : Nonempty (Module.Basis (Fin (picard (n.X s))) ℤ (NS (n.X s)))
  discriminant : ∃! a : ℝ, HasDisc (n.X s) a

structure Estimates (s₀ : n.Space) : Prop where
  good : n.Good s₀
  one : picard (n.X s₀) = 1
  smooth : Rate s₀ Nat.cast ((n.b : ℝ) / (2 * (n.p : ℝ))) n.withSmooth
  reduced : Rate s₀ Nat.cast ((n.b : ℝ) / (2 * (n.p : ℝ))) n.withCurve
  several (hd : n.d = 4) (k : ℕ) (h : 1 ≤ k) (h' : k ≤ 19) :
    Rate s₀ Nat.cast (21 / 2) (n.withSeveral k)
  disc (hd : n.d = 4) (k : ℕ) (h : 1 ≤ k) (h' : k ≤ 19) :
    Rate s₀ id (21 / (4 * (k : ℝ))) (n.withDisc k)

end Deg

/-- Distance theorem (`thm:surfaces`). -/
def Statement : Prop :=
  ∀ n : Deg,
    (∀ s, n.Good s → n.Facts s) ∧
    ∃ S, n.IsHilbert S ∧ ∀ s₀ ∈ S, n.Estimates s₀

/-! Two elementary checks for the Hilbert set convention. -/

theorem rational_point_over {B : Scheme.{0}} (p : B ⟶ Sp ℚ) (x : Sp ℚ ⟶ B) :
    x ≫ p = 𝟙 _ :=
  (Sp.map_pre _).symm.trans
    ((congrArg Sp.map (Subsingleton.elim ..)).trans (Sp.map_pre _))

open Limits in
theorem cover_surj {B Y : Scheme.{0}} (f : Y ⟶ B) [IsFinite f]
    (h : Dense {b : B | ∃ P : Sp ℚ ⟶ B,
      b = P default ∧ ConnectedSpace (pullback P f : Scheme)}) :
    Function.Surjective f := by
  intro b
  refine closure_minimal ?_ f.isClosedMap.isClosed_range (h b)
  rintro _ ⟨P,rfl,hP⟩
  obtain ⟨t⟩ := (inferInstance : Nonempty (pullback P f : Scheme))
  refine ⟨pullback.snd P f t, ?_⟩
  rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]
  exact congrArg P (Subsingleton.elim ..)

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface
