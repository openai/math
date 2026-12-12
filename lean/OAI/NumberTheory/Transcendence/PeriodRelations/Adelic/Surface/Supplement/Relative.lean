module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Infinitesimal.SurfacePeriods
public import OAI.NumberTheory.Transcendence.MumfordTate.H.IVHSReduction

/-!
# Supplement to the surface rank/transversality statements

Checks on conventions:

* local transport including integral cohomology;
* quotient frames match holomorphic frames in **algebraic de Rham**
  trivializations (relative over basic open).
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry Function Module Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Supplement

open Betti MumfordTate.H.CI MumfordTate.H.IVHS

/-! ## Transport and Hodge numbers -/

variable (n : Deg)

/-- A neighborhood has parallel transport in integral (and other)
cohomology, preserving primitive lattice. -/
structure Window (V : Set n.Space) : Prop where
  bijective (R : Type) [CommRing R] (i : ℤ) (s) (hs : s ∈ V) :
    Bijective (pullH R (n.inclusion V s hs) i)
  carries (s t) (hs : s ∈ V) (ht : t ∈ V)
      (x y : cohom ℝ (n.incidence V) 2) :
    let p := pullH ℝ (n.inclusion V s hs) 2
    let q := pullH ℝ (n.inclusion V t ht) 2
    pairing _ (p x) (p y) = pairing _ (q x) (q y) ∧
    (p x = n.hyperplane s ↔ q x = n.hyperplane t) ∧
    (p x ∈ n.primitive s ↔ q x ∈ n.primitive t)

structure WindowChecks : Prop where
  windows (n : Deg) (s : n.Space) (hs : n.Good s) :
    ∀ U ∈ 𝓝 s, ∃ V ∈ 𝓝 s, V ⊆ U ∧ Window n V
  genus (n : Deg) (s : n.Space) (hs : n.Good s) :
    let O := (n.X s).X.𝒪.self
    letI := O.scalar (n.X s).π.spSections
    FiniteDimensional ℂ (O.ab.H 2) ∧ finrank ℂ (O.ab.H 2) = n.p

/-! ## Algebraic trivializations

Basis of relative de Rham degree two, adapted to Fil¹, over a
principal open over ℚ. Last p columns frame the quotient.
-/

/-- The two groups are cohomology of the relative de Rham complex,
respectively its cut in form degrees ≥ 1. -/
structure Adapted {R : Type} [CommRing R] (X : SchFT R) (r p : ℕ) where
  full : Basis (Fin r ⊕ Fin p) R (Full X 2)
  cut : Basis (Fin r) R (Cut 1 X 2)
  eq (i) : inc 1 X 2 (cut i) = full (.inl i)

/-- Period on a fiber (via single-scheme cell identification). -/
def compare (X : SchFT ℂ) (i : ℤ) :
    Full X i →ₗ[ℂ] cohom ℂ (X.pt idC) i :=
  let Y := Cell.single X
  (Cell.singleB idC ℂ i X).toLinearMap ∘ₗ
    Y.period (RingHom.id ℂ) i ∘ₗ Y.fromN i ∘ₗ
    (Full.single X i).symm.toLinearMap

abbrev ParamRing := MvPolynomial n.Index ℚ

variable {n}
abbrev family (D : ParamRing n) : Eqns n.fmt (Localization.Away D) :=
  (Eqns.coeffIso _ _).symm (fun i => algebraMap (ParamRing n) _ (MvPolynomial.X i))

variable {D : ParamRing n} {r : ℕ} (a : Adapted (family D).scheme r n.p)

/-- A trivialization on D evaluates to a moving basis of Betti
cohomology by comparison. -/
def Evaluated (x : (Fin r ⊕ Fin n.p) → n.Sec) : Prop :=
  ∀ s ∈ n.onOpen D, ∀ (t : Localization.Away D →+* ℂ)
      (h : (family D).map t = n.eqn s) i,
    x i s = compare _ 2 (Full.sp ((family D).cart t h) 2 (a.full i))

/-- Specialization of adapted bases. -/
def AdaptedPull : Prop :=
  ∀ (S : Type) [CommRing S] (t : Localization.Away D →+* S)
    (Y : SchFT S) (c : SFT.Cart (Sp.map t) Y (family D).scheme),
    ∃ b : Adapted Y r n.p, (∀ i, Full.sp c 2 (a.full i) = b.full i) ∧
      ∀ i, Cut.sp 1 c 2 (a.cut i) = b.cut i

structure FrameChecks : Prop where
  period (n : Deg) (s) (hs : n.Good s) :
    Bijective (compare (n.X s) 2) ∧
      ∀ x, compare (n.X s) 2 x ∈ filOne (n.X s) ↔ x ∈ Set.range (inc 1 _ 2)
  cover (n : Deg) (s) (hs : n.Good s) :
    ∃ D, s ∈ n.onOpen D ∧ (family D).Good ∧
      ∃ r, Nonempty (Adapted (family D).scheme r n.p)
  eval {n : Deg} (D : ParamRing n) :
    IsOpen (n.onOpen D) ∧ ∀ s ∈ n.onOpen D, ∃! t : Localization.Away D →+* ℂ,
      (family D).map t = n.eqn s
  pull {n : Deg} {D : ParamRing n} (h : (family D).Good)
      {r} (a : Adapted (family D).scheme r n.p) :
    AdaptedPull a ∧ ∃ x, Evaluated a x
  criterion {n : Deg} {D : ParamRing n} (h : (family D).Good)
      {r} (a : Adapted (family D).scheme r n.p) (x) (hx : Evaluated a x)
      (s) (hs : s ∈ n.onOpen D) (L : n.Row)
      (k : ∀ᶠ t in 𝓝 s, LinearMap.ker (L t) = filOne (n.X t) ∧ Surjective (L t)) :
    n.QuotientFrame s L ↔
      ∀ i, AnalyticAt ℂ (fun t => L t (x (.inr i) t)) s

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Surface.Supplement
