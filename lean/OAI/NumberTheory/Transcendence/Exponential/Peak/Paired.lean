module

public import OAI.NumberTheory.Transcendence.Exponential.Peak.Defs
public import OAI.NumberTheory.Transcendence.Exponential.Transport.Pair
public import OAI.NumberTheory.Transcendence.Geo.Point.AChart
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs

/-!
# EP: paired peak letters

See `Pair.Peaked`. We use the geometric, affinoid-chart definition of
dagger morphisms (detailed convention below).
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Matrix Filter

namespace OAI.NumberTheory.Transcendence.Exponential

variable {p : ℕ} [Fact p.Prime]

namespace Peak

/-! ## Integral-points domains

We even allow a nonflat model, over an arbitrary base ring equipped with
the indicated maps. We don't require the group law to extend. -/

/-- A quasi-projective model, with base-change identification over qbar. -/
structure Model (G : AGp (Sp qbar)) (ρ : qbar →+* ℂ_[p]) where
  R : Type
  [commRing : CommRing R]
  i : R →+* qbar
  localMap : R →+* 𝓞_ℂ_[p]
  agrees : (algebraMap 𝓞_ℂ_[p] ℂ_[p]).comp localMap = ρ.comp i
  X : Scheme.{0}
  π : X ⟶ Sp R
  qp : IsQuasiProjective π
  incl : G.alg.X ⟶ X
  pb : IsPullback incl G.alg.π π (Sp.map i)

attribute [instance] Model.commRing

/-- Geometric points of the tube. -/
def Model.tube {G : AGp (Sp qbar)} {ρ : qbar →+* ℂ_[p]} (m : Model G ρ) :
    Set (G.pt (Sp.pt ρ)) :=
  { x | ∃ y, m.π.pt y = Sp.pt m.localMap ∧
    y.map (algebraMap 𝓞_ℂ_[p] ℂ_[p]) = m.incl.pt x.val }

/-! ## Dagger homomorphisms: convention

The theorem works for a weakening of the dagger hypothesis. For precision,
here is our convention for dagger morphisms. We need these only for smooth
algebraic varieties (or admissible opens therein). We use direct definitions,
not comparison of foundations of nonarchimedean geometry.

* Use geometric definitions, i.e. test over complete algebraically closed
  extensions (in particular Cp when working over a finite extension of Qp).
  A morphism over the ground field includes compatible morphisms on base
  change. Likewise containment of domains, e.g. "the integral-points domain
  must lie in U", includes containment on geometric points. Only the
  geometric map over Cp, not its field of definition, matters for this theorem.
* Use the affinoid-chart convention. In the analytification:
  * As usual keep track also of Artinian points, i.e. points of the variety
    on finite-dimensional local algebras, with membership in domains given
    by reduction (to the residue field).
  * For every affine chart (affine open after base change, algebra generators as
    coordinates) use the unit domain where those coordinates have norm ≤ 1. Dagger
    functions there are Washnitzer series in the coordinates: power series
    converging with some margin (some radius > 1); here seen as functions,
    by evaluation on Artinian points. See `Series`. Evaluation here uses
    any compatible finite-dimensional topology (equivalently we can ask
    about evaluations on Artinian points with an arbitrary algebra norm
    given). We allow charts and regular functions to be taken already
    before a field extension, as usual still evaluating on points over
    the extension (cf. `AChart.pullback`, `pullback_ev`).
  * Use Tate admissibility by rational covers. Thus, in particular, on a
    unit domain a covering being admissible means by admissible opens and admitting
    a finite rational refinement (as a refinement we also allow equality).
    We take rational domains in the form
    `|f₀| ≥ max(1, |f₁|, ..., |fₛ|)` on a unit domain, with dagger functions
    (normalized presentation; 1 itself among the functions).
* For morphisms to algebraic analytifications one can now simply use a chart
  definition throughout: a natural map on points (also Artinian points)
  that is dagger, i.e.
  (1) inverse images of Zariski covers are admissible covers: on **each**
      unit domain in the source of the map (so the unit domain must be wholly
      contained in the admissible open where the map is defined), they admit a
      finite rational refinement, and
  (2) on each such unit domain, regular functions defined at the images pull
      back to dagger functions there.
  These are the admissibility and pullback-of-sections requirements in chart
  form. Recall in (1) Zariski coverings are the gluings used in defining
  analytification; in (2) the source carries the structure induced by the
  ambient analytification, so the functions on these domains are again the
  dagger functions specified above.

For our hypotheses, we retain only these direct clauses over Cp; indeed in
(1)-(2) we test on algebraic charts over qbar and with finite Zariski covers
and regular functions over qbar on the target. We can even drop admissibility
or openness assumptions on U itself. Thus no separate formalization of, say,
G-topologies, GAGA theorems or Tate acyclicity is required. We don't claim a
comparison with other ways of giving definitions (e.g. the full category of
dagger spaces as locally ringed sites).
-/

namespace Dagger

/-- Washnitzer series. Bounds parametrized by a constant and a radius `exp a`.
Grouped by total degree (or allowing lower degree terms as well). -/
structure Series (p : ℕ) [Fact p.Prime] (ι : Type) where
  term : ℕ → MvPolynomial ι ℂ_[p]
  degree (n) : (term n).totalDegree ≤ n
  decay : ∃ (a : ℝ), 0 < a ∧ ∃ b : ℝ,
    ∀ n d, ‖(term n).coeff d‖ ≤ Real.exp (b - a * n)

/-- Value at a tuple (used only with bounded coordinates). -/
def Series.value {ι} (f : Series p ι) (x : ι → ℂ_[p]) : ℂ_[p] :=
  ∑' n, MvPolynomial.eval x (f.term n)

variable {G H : AGp (Sp qbar)} {ρ : qbar →+* ℂ_[p]}

/-- Unit domain of an affine chart. -/
def unitDomain (ρ : qbar →+* ℂ_[p]) (r : AChart G.alg.π) :
    Set (G.pt (Sp.pt ρ)) :=
  { x | x.val.support ∈ r.U ∧ ∀ i, ‖r.ev x.val i‖ ≤ 1 }

/-- Rational subdomain. -/
def isRational (r : AChart G.alg.π) (S : Set (G.pt (Sp.pt ρ))) : Prop :=
  ∃ (f : Series p r.I) (l : Finset (Series p r.I)), S =
    { x ∈ unitDomain ρ r |
      1 ≤ ‖f.value (r.ev x.val)‖ ∧
      ∀ g ∈ l, ‖g.value (r.ev x.val)‖ ≤ ‖f.value (r.ev x.val)‖ }

section

variable (G) {A B : Type} [CommRing A] [CommRing B] [Algebra ℂ_[p] A] [Algebra ℂ_[p] B]

/-- Points on a Cp-algebra. -/
abbrev points (G : AGp (Sp qbar)) (ρ : qbar →+* ℂ_[p]) (A : Type) [CommRing A]
    [Algebra ℂ_[p] A] :=
  G.pt ((Sp.pt ρ).map (algebraMap ℂ_[p] A))

/-- Extension to A. -/
def lift : G.pt (Sp.pt ρ) →+ points G ρ A :=
  G.map _ rfl

/-- Reduction via π. -/
def red (π : A →ₐ[ℂ_[p]] ℂ_[p]) : points G ρ A →+ G.pt (Sp.pt ρ) :=
  G.map π (by rw [Scheme.pt.map_map, π.comp_algebraMap]; exact Scheme.pt.map_id _)

def map (φ : A →ₐ[ℂ_[p]] B) : points G ρ A →+ points G ρ B :=
  G.map φ (by rw [Scheme.pt.map_map, φ.comp_algebraMap])

end
end Dagger

open Dagger

/-- Geometric dagger homomorphism, keeping only the clauses indicated above.
Functions are taken with junk values off their stated domains. -/
structure Dagger (G H : AGp (Sp qbar)) (ρ : qbar →+* ℂ_[p]) where
  U : AddSubgroup (G.pt (Sp.pt ρ))
  geo : G.pt (Sp.pt ρ) → H.pt (Sp.pt ρ)
  artin {A : Type} [CommRing A] [IsLocalRing A] [Algebra ℂ_[p] A]
    [FiniteDimensional ℂ_[p] A] :
    points G ρ A → points H ρ A

  geo_add {x y} : x ∈ U → y ∈ U → geo (x + y) = geo x + geo y
  artin_add {A : Type} [CommRing A] [IsLocalRing A] [Algebra ℂ_[p] A]
    [FiniteDimensional ℂ_[p] A]
    (π : A →ₐ[ℂ_[p]] ℂ_[p]) {x y} :
    red G π x ∈ U → red G π y ∈ U → artin (x + y) = artin x + artin y
  artin_lift {A : Type} [CommRing A] [IsLocalRing A] [Algebra ℂ_[p] A]
    [FiniteDimensional ℂ_[p] A]
    {x} : x ∈ U → artin (lift G (A := A) x) = lift H (geo x)
  red_artin {A : Type} [CommRing A] [IsLocalRing A] [Algebra ℂ_[p] A]
    [FiniteDimensional ℂ_[p] A]
    (π : A →ₐ[ℂ_[p]] ℂ_[p]) {x} :
    red G π x ∈ U → red H π (artin x) = geo (red G π x)
  artin_map {A B : Type} [CommRing A] [IsLocalRing A] [Algebra ℂ_[p] A]
    [FiniteDimensional ℂ_[p] A] [CommRing B] [IsLocalRing B] [Algebra ℂ_[p] B]
    [FiniteDimensional ℂ_[p] B]
    (π : A →ₐ[ℂ_[p]] ℂ_[p]) (φ : A →ₐ[ℂ_[p]] B) {x} :
    red G π x ∈ U → artin (Dagger.map G φ x) = Dagger.map H φ (artin x)

  covers (r : AChart G.alg.π) (hr : ∀ x ∈ unitDomain ρ r, x ∈ U)
    (c : Finset H.alg.X.Opens) (hc : ∀ y : H.alg.X, ∃ V ∈ c, y ∈ V) :
    ∃ d : Finset (Set (G.pt (Sp.pt ρ))),
      (∀ x ∈ unitDomain ρ r, ∃ S ∈ d, x ∈ S) ∧
      (∀ S ∈ d, isRational r S ∧ ∃ V ∈ c, ∀ x ∈ S, (geo x).val.support ∈ V)

  sections (r : AChart G.alg.π) (hr : ∀ x ∈ unitDomain ρ r, x ∈ U)
    (s : H.alg.X.Raw)
    (hs : ∀ x ∈ unitDomain ρ r, H.alg.X.RegAt (geo x).val.support s) :
    ∃ f : Series p r.I, ∀ {A : Type} [NormedCommRing A] [IsLocalRing A]
      [NormedAlgebra ℂ_[p] A] [FiniteDimensional ℂ_[p] A]
      (π : A →ₐ[ℂ_[p]] ℂ_[p]) (x : points G ρ A), red G π x ∈ unitDomain ρ r →
      HasSum (fun n => MvPolynomial.aeval (r.ev x.val) (f.term n)) ((artin x).val.eval s)

/-! ## Matching division data -/

variable {K : IntermediateField ℚ ℂ} [NumberField K]
variable {ι κ : Type} (P : Peak K ι) (Q : Peak K κ) (ρ : qbar →+* ℂ_[p])

def jLocal : P.L →+ P.geom.pt (Sp.pt ρ) :=
  (P.geom.ratMap (Sp.pt ρ)).comp P.jGeom

def gridLocal {n : ℕ} (x : ι → ZMod n) : P.geom.pt (Sp.pt ρ) :=
  P.geom.ratMap (Sp.pt ρ) (P.gridGeom x)

/-- Division data on the geometric fibre, using `Rep`. -/
def RepGeom {n : ℕ} (x : ι → ZMod n) (a : P.geom.ratPt) (u : P.L) : Prop :=
  P.Rep x (P.geomPt a) u

/-- All the ℓ-power grids in the tube. -/
def GridsInTube (m : Model P.geom ρ) (ℓ : Nat.Primes) : Prop :=
  ∀ (k : ℕ) (x : ι → ZMod (ℓ.1 ^ k)), P.gridLocal ρ x ∈ m.tube

/-- Pairing input data for peak letters (P left, Q right). -/
structure Link where
  lat : Q.L →+ P.L
  f : Dagger Q.geom P.geom ρ
  model : Model Q.geom ρ
  mem (u) : Q.jLocal ρ u ∈ f.U
  compat (u) : f.geo (Q.jLocal ρ u) = P.jLocal ρ (lat u)
  tube_mem : ∀ x ∈ model.tube, x ∈ f.U
  grids : ∀ᶠ ℓ in cofinite, Q.GridsInTube ρ model ℓ

variable [Fintype ι] [Fintype κ]

def dualVector (v : ι → ℂ_[p]) :=
  ((AGp.extendBasis (Sp.pt ρ) P.dGeom).equivFun.symm v).dualPt

namespace Link

variable {P Q ρ} (L : Link P Q ρ)

lemma finiteDimensional_dual (k : Type*) [Field k] : FiniteDimensional k (DualNumber k) := by
  exact inferInstanceAs (FiniteDimensional k (k × k))

attribute [local instance] finiteDimensional_dual

/-- de Rham transport given by derivative pullback. -/
def IsDR (D : Matrix κ ι ℂ_[p]) : Prop :=
  ∀ v, L.f.artin (Q.dualVector ρ v) = P.dualVector ρ (Dᵀ *ᵥ v)

/-- Étale pairing map at level n. Its transpose on Λ/n is
`(a,u) ↦ (f(a), λ u)`, at the fixed p-adic embedding on both sides,
so no additional twist (same identification of Tate generator on each). -/
def IsEtMod {n : ℕ} (T : Matrix κ ι (ZMod n)) : Prop :=
  ∀ x a u, Q.RepGeom x a u →
    Q.geom.ratMap (Sp.pt ρ) a ∈ L.f.U ∧
    ∃ b, P.RepGeom (Tᵀ *ᵥ x) b (L.lat u) ∧
      L.f.geo (Q.geom.ratMap (Sp.pt ρ) a) = P.geom.ratMap (Sp.pt ρ) b

/-- Étale transport for the indicated ℓ. -/
def IsEt (ℓ : Nat.Primes) (T : Matrix κ ι ℤ_[ℓ.1]) : Prop :=
  ∀ k, L.IsEtMod (T.map (PadicInt.toZModPow k))

end Link
end Peak

namespace Transport.Pair

open Peak

variable {K : IntermediateField ℚ ℂ} [NumberField K] {ι : Type} [DecidableEq ι] [Fintype ι]
  (X : Pair K p ι) (ρ : qbar →+* ℂ_[p])

/-- Paired peak letter at embedding ρ. We use coordinates: in particular
Λ bases adapted to the lattice quotient (an available choice; see
`Peak.exists_adapted`). As in `Peak` it suffices to have invertible period
comparison at the distinguished embedding.

The requirement in EP that the transports be isomorphisms is present since
both `X.tr` and `X.tt ℓ` are invertible (in particular we write both sides with
a common rank). As usual entries `X.tt ℓ` for bad small
primes are arbitrary; only sufficiently large ℓ matter. -/
def Peaked : Prop :=
  ∃ (P Q : Peak K ι) (L : Link P Q ρ),
    P.ExtensionType ∧ Q.ExtensionType ∧ P.Adapted ∧ Q.Adapted ∧
    P.IsLetter X.left ∧ Q.IsLetter X.right ∧
    L.IsDR X.tr.val ∧
    ∀ᶠ ℓ in cofinite, L.IsEt ℓ (X.tt ℓ).val

end Transport.Pair

/-- Backing statement for the pairing transport hypotheses: their recipes
define maps. Bijectivity is required separately in `Peaked`. -/
def LinkFacts : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (p : ℕ) [Fact p.Prime]
    (ρ : qbar →+* ℂ_[p]) (ι κ : Type) [Fintype ι] [Fintype κ]
    (P : Peak K ι) (Q : Peak K κ) (L : Peak.Link P Q ρ),
    (∃! D, L.IsDR D) ∧
    ∀ ℓ, Q.GridsInTube ρ L.model ℓ → ∃! T, L.IsEt ℓ T

end OAI.NumberTheory.Transcendence.Exponential
