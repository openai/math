module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Truncated Vojta inequalities and strong Bombieri–Lang

The point field, counting function and Weil heights below fix the normalizations
in the bounded-degree height inequalities.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Filter NumberField
open scoped Classical nonZeroDivisors TensorProduct

namespace OAI.NumberTheory.Vojta

variable {X Y : Scheme.{0}} {k : Type} [Field k]

abbrev sp (R : Type) [CommRing R] := Spec (.of R)
abbrev spMap {R S : Type} [CommRing R] [CommRing S] (h : R →+* S) : sp S ⟶ sp R :=
  Spec.map (CommRingCat.ofHom h)

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Closed immersion in some finite projective space over Y. -/
def Projective (π : X ⟶ Y) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (g : X ⟶ Proj (MvPolynomial.homogeneousSubmodule ι ℤ)),
    IsClosedImmersion (prod.lift π g)

/-! ### Line bundles -/

/-- Everywhere locally isomorphic to the structure sheaf. -/
def IsLine (L : X.Modules) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ Nonempty (SheafOfModules.over L U ≅ SheafOfModules.unit _)

abbrev O (x : X) := (X.presheaf.stalk x : Type)
abbrev stalk (L : X.Modules) (x : X) := (L.presheaf.stalk x : Type)
abbrev germ (L : X.Modules) {U : X.Opens} (s : Γ(L, U)) (x : X) (hx : x ∈ U) : stalk L x :=
  L.presheaf.germ U x hx s

abbrev presheaf (L : X.Modules) :
    PresheafOfModules.{0} (X.presheaf ⋙ forget₂ _ RingCat) := L.val

scoped instance (L : X.Modules) (x : X) : Module (O x) (stalk L x) :=
  inferInstanceAs (Module (X.presheaf.stalk x) ↑(TopCat.Presheaf.stalk (presheaf L).presheaf x))

def Generates (L : X.Modules) {U : X.Opens} (s : Γ(L, U)) (x : X) (hx : x ∈ U) : Prop :=
  Submodule.span (O x) {germ L s x hx} = ⊤

abbrev pb (f : Y ⟶ X) (L : X.Modules) := (Scheme.Modules.pullback f).obj L

open MonoidalCategory in
def tensor (L M : X.Modules) : X.Modules :=
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (presheaf L ⊗ presheaf M :)

def tensorPow (L : X.Modules) (n : ℕ) : X.Modules :=
  (fun M => tensor M L)^[n] (.unit X.ringCatSheaf)

def Ample (L : X.Modules) : Prop :=
  ∀ x : X, ∃ (n : ℕ) (_ : 0 < n), let M := tensorPow L n
    ∃ (s : Γ(M, ⊤)) (U : X.affineOpens), x ∈ U.1 ∧ (∀ y, y ∈ U.1 ↔ Generates M s y trivial)

abbrev globals (π : X ⟶ sp k) (L : X.Modules) : Module k Γ(L, ⊤) :=
  Module.compHom _ (π.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)

def dimensionOfSections (π : X ⟶ sp k) (L : X.Modules) :=
  letI := globals π L
  Module.finrank k Γ(L, ⊤)

def Big (π : X ⟶ sp k) (L : X.Modules) : Prop :=
  ∃ d : ℕ, topologicalKrullDim X = d ∧
    ∃ C : ℕ, ∃ᶠ n in atTop, n ^ d ≤ C * dimensionOfSections π (tensorPow L n)

/-! ### Divisors and canonical line -/

def vanishing (D : Set X) : X.IdealSheafData :=
  .vanishingIdeal (.closure D)

def idealAt (I : X.IdealSheafData) (x : X) : Ideal (O x) :=
  ⨆ (U : X.affineOpens) (hx : x ∈ U.1), (I.ideal U).map (X.presheaf.germ U x hx).hom

/-- Product of distinct members of a regular system of parameters. -/
def Crossing {R : Type} [CommRing R] [IsLocalRing R] (I : Ideal R) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (z : ι → R),
    Function.Injective z ∧
    IsLocalRing.maximalIdeal R = Ideal.span (Set.range z) ∧
    ringKrullDim R = (Nat.card ι : WithBot ℕ∞) ∧
    ∃ (n : ℕ) (i : Fin n → ι), Function.Injective i ∧ I = Ideal.span {∏ j, z (i j)}

def HasSimpleNormalCrossings (D : X.IdealSheafData) : Prop :=
  ∀ x, Crossing (idealAt D x)

/-- Geometric normal crossings, as in [CV]: crossings étale locally. -/
def HasNormalCrossings (D : X.IdealSheafData) : Prop :=
  ∀ x, ∃ (Y : Scheme.{0}) (p : Y ⟶ X), Etale p ∧
    ∃ y, p y = x ∧ Crossing (idealAt (D.comap p) y)

def IsEffectiveCartier (D : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ (U : X.affineOpens) (_ : x ∈ U.1) (a : Γ(X, U)),
    a ∈ (Γ(X, U))⁰ ∧ D.ideal U = Ideal.span {a}

/-- Line of D: line with section cutting out D. -/
def LineOf (D : X.IdealSheafData) (L : X.Modules) : Prop :=
  IsLine L ∧ ∃ s : Γ(L, ⊤), ∀ x, ∃ e : stalk L x ≃ₗ[O x] O x,
    let a := e (germ L s x trivial)
    idealAt D x = Ideal.span {a} ∧ a ∈ (O x)⁰

/-- Free locally, rank n: local sections forming stalkwise bases. -/
def IsLocallyFreeOfRank (M : X.Modules) (n : ℕ) : Prop :=
  ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ ∃ s : Fin n → Γ(M, U),
    ∀ y (hy : y ∈ U), ∃ b : Module.Basis (Fin n) (O y) (stalk M y),
      ∀ i, b i = M.presheaf.germ U y hy (s i)

/-- Exterior product: alternating map of module sheaves. -/
structure Alt (M P : X.Modules) (n : ℕ) where
  app (U : X.Opens) : Γ(M, U) [⋀^Fin n]→ₗ[Γ(X, U)] Γ(P, U)
  natural {U V : X.Opens} (i : V ⟶ U) (v : Fin n → Γ(M, U)) :
    P.presheaf.map i.op (app U v) =
      app V (fun j => M.presheaf.map i.op (v j))

/-- P is exterior power sheaf via universal property. -/
def IsExteriorPower (M P : X.Modules) (n : ℕ) : Prop :=
  ∃ a : Alt M P n, ∀ (N : X.Modules) (b : Alt M N n),
    ∃! h : P ⟶ N, ∀ U v, h.app U (a.app U v) = b.app U v

/-- Kähler differential sheaf via universal property
(Mathlib derivations into module sheaves). -/
def IsKaehlerDifferentialSheaf {S : Scheme.{0}} (f : X ⟶ S) (M : X.Modules) : Prop :=
  ∃ d : PresheafOfModulesOfCommRing.Derivation (F := TopologicalSpace.Opens.map f.base) M.val f.c,
    ∀ N : X.Modules, Function.Bijective (fun h : M ⟶ N => d.postcomp h.val)

def Canonical (π : X ⟶ sp k) (K : X.Modules) : Prop :=
  IsLine K ∧ ∃ (n : ℕ) (M : X.Modules),
    IsKaehlerDifferentialSheaf π M ∧ IsLocallyFreeOfRank M n ∧ IsExteriorPower M K n

def IsLogCanonicalBundle (π : X ⟶ sp k) (D : X.IdealSheafData) (L : X.Modules) : Prop :=
  ∃ K B, Canonical π K ∧ LineOf D B ∧ Nonempty (L ≅ tensor K B)

def logCanonicalBundle (π : X ⟶ sp k) (D : X.IdealSheafData) : X.Modules :=
  letI : Nonempty X.Modules := ⟨.unit X.ringCatSheaf⟩
  Classical.epsilon (IsLogCanonicalBundle π D)

/-! ### Heights and counts -/

abbrev supp {R : Type} [CommRing R] [IsLocalRing R] (x : sp R ⟶ X) : X :=
  x (IsLocalRing.closedPoint R)

abbrev Pt (π : X ⟶ sp k) (F : Type) [Field F] [Algebra k F] :=
  {x : sp F ⟶ X // x ≫ π = spMap (algebraMap k F)}
abbrev AlgPt (π : X ⟶ sp k) := Pt π (AlgebraicClosure k)

section Arithmetic
variable [NumberField k] {π : X ⟶ sp k} {L : X.Modules}

/-- Presents F=k(x) and the point over it. -/
structure FieldOfDefinition (x : AlgPt π) where
  F : IntermediateField k (AlgebraicClosure k)
  num : NumberField F
  finite : Module.Finite k F
  desc : Pt π F
  extends_eq : spMap F.val.toRingHom ≫ desc.val = x.val
  minimal (E : IntermediateField k (AlgebraicClosure k)) (y : Pt π E) :
    spMap E.val.toRingHom ≫ y.val = x.val → F ≤ E

attribute [local instance] FieldOfDefinition.num

def normalizedLogDiscriminant (F : Type) [Field F] [NumberField F] : ℝ :=
  Real.log |NumberField.discr F| / Module.finrank ℚ F

abbrev Primes (F : Type) [Field F] [NumberField F] :=
  IsDedekindDomain.HeightOneSpectrum (𝓞 F)

abbrev integers (S : Finset (Primes k)) := Set.integer (S : Set (Primes k)) k

structure CountingModel (π : X ⟶ sp k) where
  S₀ : Finset (Primes k) -- infinite places implicit
  Y : Scheme.{0}
  model : Y ⟶ sp (integers S₀)
  proper : IsProper model
  j : X ⟶ Y
  genericFibre : IsPullback j π model (spMap (integers S₀).val.toRingHom)

variable {F : Type} [Field F] [NumberField F] [Algebra k F]

def Good (M : CountingModel π) (w : Primes F) : Prop :=
  ∀ v ∈ M.S₀, w.asIdeal.comap (algebraMap (𝓞 k) (𝓞 F)) ≠ v.asIdeal

abbrev dvr (w : Primes F) := (w.valuation F).valuationSubring

def Hit (M : CountingModel π) (D : Set X) (x : Pt π F) (w : Primes F) : Prop :=
  Good M w ∧ ∃ y : sp (dvr w) ⟶ M.Y,
    spMap (dvr w).subtype ≫ y = x.val ≫ M.j ∧ supp y ∈ closure (M.j '' D)

def logAbsoluteNorm (w : Primes F) := Real.log w.asIdeal.absNorm

def count (M : CountingModel π) (D : Set X) (x : Pt π F) : ℝ :=
  (∑ᶠ w, if Hit M D x w then logAbsoluteNorm w else 0) / Module.finrank ℚ F

structure Model (π : X ⟶ sp k) (L : X.Modules) where
  Y : Scheme.{0}
  base : Y ⟶ sp (𝓞 k)
  proper : IsProper base
  j : X ⟶ Y
  genericFibre : IsPullback j π base (spMap (algebraMap (𝓞 k) k))
  ext : Y.Modules
  line : IsLine ext
  ident : pb j ext ≅ L

/-- Use arbitrary bases at stalks, hence also in fibres. -/
abbrev StalkCoordinates (L : X.Modules) := ∀ x, stalk L x ≃ₗ[O x] O x

/-- Value of a section. -/
def value {E : Type} [CommRing E] [IsLocalRing E] (b : StalkCoordinates L) {U : X.Opens}
    (s : Γ(L, U)) (x : sp E ⟶ X) (hx : supp x ∈ U) : E :=
  Scheme.stalkClosedPointTo x (b _ (germ L s _ hx))

/-- A continuous Hermitian metric at infinity. Scale is norm of the basis vector.
Continuity means continuity of the norm in local frames in the usual topology
(on affines: pointwise convergence on the ring). -/
structure Hermitian (π : X ⟶ sp k) (b : StalkCoordinates L) where
  scale : (sp ℂ ⟶ X) → ℝ
  pos : ∀ x, 0 < scale x
  conj : ∀ x, scale (spMap (starRingEnd ℂ) ≫ x) = scale x
  continuous (U : X.Opens) (s : Γ(L, U)) (frame : ∀ x hx, Generates L s x hx)
      (R : Type) [CommRing R] (i : sp R ⟶ X) [IsOpenImmersion i] (hi : ∀ y, i y ∈ U)
      (σ : sp ℂ ⟶ sp k) :
    letI : TopologicalSpace (R →+* ℂ) := .induced (fun p => (p : R → ℂ)) inferInstance
    ContinuousOn (fun p : R →+* ℂ =>
      let x := spMap p ≫ i
      scale x * ‖value b s x (hi _)‖) {p | (spMap p ≫ i) ≫ π = σ}

abbrev Kv (w : Primes F) := w.adicCompletion F
abbrev valV (w : Primes F) : Valuation (Kv w) (WithZero (Multiplicative ℤ)) := Valued.v
abbrev Ov (w : Primes F) := (valV w).valuationSubring

def restrictSection (m : Model π L) {U : m.Y.Opens} (s : Γ(m.ext, U)) :
    Γ(L, m.j ⁻¹ᵁ U) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction m.j).homEquiv _ _ m.ident.hom).app U s

def Extends (m : Model π L) (x : Pt π F) (w : Primes F) (y : sp (Ov w) ⟶ m.Y) : Prop :=
  spMap (Ov w).subtype ≫ y = spMap (algebraMap F (Kv w)) ≫ x.val ≫ m.j

/-- Order of a nonzero fibre vector in the model lattice: for any local
frame at the reduction (its value generates the lattice), the vector divided
by that value has the given order. Valuation multiplicative, exp(−1)
on a uniformizer. -/
def IsOrder (m : Model π L) (b : StalkCoordinates L) (x : Pt π F)
    (w : Primes F) (a : F) (n : ℤ) : Prop :=
  ∀ y, Extends m x w y →
    ∀ (U : m.Y.Opens) (_ : supp y ∈ U) (s : Γ(m.ext, U))
      (_ : ∀ z hz, Generates m.ext s z hz),
    ∃ hx, valV w (algebraMap F (Kv w) (a / value b (restrictSection m s) x.val hx)) =
      WithZero.exp (-n)

def ord (m : Model π L) (b : StalkCoordinates L) (x : Pt π F) (w : Primes F) (a : F) :=
  Classical.epsilon (IsOrder m b x w a)

def formula (m : Model π L) (b : StalkCoordinates L) (H : Hermitian π b) (x : Pt π F) (a : F) : ℝ :=
  ((∑ᶠ w, logAbsoluteNorm w * ord m b x w a) -
    (∑ w : InfinitePlace F, w.mult *
      Real.log (H.scale (spMap w.embedding ≫ x.val) * ‖w.embedding a‖))) /
    Module.finrank ℚ F

/-- Absolute logarithmic Weil height, up to bounded error. -/
def Weil (L : X.Modules) (h : AlgPt π → ℝ) : Prop :=
  ∃ (m : Model π L) (b : StalkCoordinates L) (H : Hermitian π b) (C : ℝ),
    ∀ x : AlgPt π, ∀ P : FieldOfDefinition x, |h x - formula m b H P.desc 1| ≤ C

/-! ### Theorem A -/

def TruncatedHeightInequality : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    (X : Scheme.{0}) (π : X ⟶ sp K) [Smooth π] [IsProper π] [IsIntegral X]
    (D : X.IdealSheafData) (_ : HasNormalCrossings D)
    (A : X.Modules) (_ : IsLine A) (_ : Big π A)
    (M : CountingModel π) (r : ℕ) (_ : 1 ≤ r) (ε : ℝ) (_ : 0 < ε),
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ (D.support : Set X) ⊆ Z ∧
      ∀ (h_KD h_A : AlgPt π → ℝ), Weil (logCanonicalBundle π D) h_KD → Weil A h_A →
        ∃ C : ℝ, ∀ x : AlgPt π, ∀ P : FieldOfDefinition x,
          supp x.val ∉ Z → Module.finrank K P.F ≤ r →
          h_KD x ≤ normalizedLogDiscriminant P.F + count M D.support P.desc + ε * h_A x + C

end Arithmetic

/-! ### The exceptional locus -/

def Birat (f : Y ⟶ X) : Prop :=
  ∃ (U : Scheme.{0}) (i : U ⟶ Y),
    IsOpenImmersion i ∧ IsDominant i ∧ IsOpenImmersion (i ≫ f) ∧ IsDominant (i ≫ f)

/-- Projective resolution with HasSimpleNormalCrossings reduced inverse boundary. -/
def Resolution (π : X ⟶ sp k) (D : Set X) (f : Y ⟶ X) : Prop :=
  IsIntegral Y ∧ Smooth (f ≫ π) ∧ Projective (f ≫ π) ∧ Birat f ∧
    HasSimpleNormalCrossings (vanishing (f ⁻¹' D))

def logK (π : X ⟶ sp k) (D : Set X) (f : Y ⟶ X) :=
  logCanonicalBundle (f ≫ π) (vanishing (f ⁻¹' D))

def GeneralType (π : X ⟶ sp k) (D : Set X) : Prop :=
  ∃ (V : Scheme.{0}) (f : V ⟶ X),
    Resolution π D f ∧ Big (f ≫ π) (logK π D f)

def IsPositiveDimensionalSubvariety (i : Y ⟶ X) : Prop :=
  IsIntegral Y ∧ IsClosedImmersion i ∧ 0 < topologicalKrullDim Y

def exceptionalUnion (π : X ⟶ sp k) (D : Set X) : Set X :=
  D ∪ {x | ∃ (Y : Scheme.{0}) (i : Y ⟶ X),
    IsPositiveDimensionalSubvariety i ∧ i ⁻¹' D ≠ Set.univ ∧
      ¬ GeneralType (i ≫ π) (i ⁻¹' D) ∧ x ∈ Set.range i}

abbrev barMap (k : Type) [Field k] := spMap (algebraMap k (AlgebraicClosure k))
abbrev proj (π : X ⟶ sp k) := pullback.fst π (barMap k)
abbrev geom (π : X ⟶ sp k) := pullback.snd π (barMap k)

def Pair (π : X ⟶ sp k) (D : Set X) : Prop :=
  GeneralType (geom π) (proj π ⁻¹' D)

def E (π : X ⟶ sp k) (D : Set X) : Set X :=
  proj π '' exceptionalUnion (geom π) (proj π ⁻¹' D)

/-! ### Threshold -/

/-- For a section, multiplicity at x from the length of the cokernel at x. -/
def mult (L : X.Modules) (s : Γ(L, ⊤)) (x : X) :=
  Module.length (O x) (stalk L x ⧸ Submodule.span (O x) {germ L s x trivial})

def zeros (L : X.Modules) (s : Γ(L, ⊤)) :=
  ∑ᶠ x, (mult L s x).toNat

/-- Curve degree (algebraically closed ground field), taking differences. -/
def IsDegree (L : X.Modules) (d : ℤ) : Prop :=
  ∃ M, IsLine M ∧ ∃ (s : Γ(tensor L M, ⊤)) (t : Γ(M, ⊤)),
    s ≠ 0 ∧ t ≠ 0 ∧ d = (zeros (tensor L M) s : ℤ) - zeros M t

def degree (L : X.Modules) := Classical.epsilon (IsDegree L)

structure Curve (X : Scheme.{0}) where
  C : Scheme.{0}
  integral : IsIntegral C
  dim : topologicalKrullDim C = 1
  i : C ⟶ X
  closed : IsClosedImmersion i

def numClass (L : X.Modules) (c : Curve X) : ℝ := degree (pb c.i L)

def NOne (X : Scheme.{0}) : Submodule ℝ (Curve X → ℝ) :=
  Submodule.span ℝ (numClass '' {L | IsLine L})

/-- Membership used on NOne, i.e. with its subspace topology. -/
def pseudoeff (X : Scheme.{0}) : Set (Curve X → ℝ) :=
  closure (Submodule.span {t : ℝ // 0 ≤ t}
    (numClass '' {L : X.Modules | ∃ D, IsEffectiveCartier D ∧ LineOf D L}) : Set (Curve X → ℝ))

def slopes (L H : X.Modules) : Set ℝ :=
  {t | 0 ≤ t ∧ numClass L - t • numClass H ∈ pseudoeff X}

def Tested (π : X ⟶ sp k) (D : Set X) (i : Y ⟶ X) : Prop :=
  IsPositiveDimensionalSubvariety i ∧ i ⁻¹' exceptionalUnion π D ≠ Set.univ

def samples (π : X ⟶ sp k) (D : Set X) (H : X.Modules) : Set (Set ℝ) :=
  {S | ∃ (Y : Scheme.{0}) (i : Y ⟶ X), Tested π D i ∧
    ∃ (V : Scheme.{0}) (f : V ⟶ Y), Resolution (i ≫ π) (i ⁻¹' D) f ∧
      S = slopes (logK (i ≫ π) (i ⁻¹' D) f) (pb (f ≫ i) H)}

def slopeThreshold (π : X ⟶ sp k) (D : Set X) (H : X.Modules) :=
  sInf (sSup '' samples (geom π) (proj π ⁻¹' D) (pb (proj π) H))

/-! ### Theorems B and C -/

attribute [local instance] FieldOfDefinition.num

def HeightBoundOnOpen : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    (X : Scheme.{0}) (π : X ⟶ sp K)
    (_ : Projective π) [GeometricallyIntegral π] (_ : 0 < topologicalKrullDim X)
    (D : Set X) (_ : IsClosed D) (_ : D ≠ Set.univ) (_ : Pair π D)
    (H : X.Modules) (_ : IsLine H) (_ : Ample H)
    (M : CountingModel π) (r : ℕ) (_ : 1 ≤ r)
    (c : ℝ) (_ : 0 < c) (_ : c < slopeThreshold π D H)
    (h_H : AlgPt π → ℝ) (_ : Weil H h_H),
    ∃ C : ℝ, ∀ x : AlgPt π, ∀ P : FieldOfDefinition x,
      supp x.val ∉ E π D → Module.finrank K P.F ≤ r →
      c * h_H x ≤ normalizedLogDiscriminant P.F + count M D P.desc + C

/-- Sections of f. -/
def sectionsOf {X Y : Scheme.{0}} (f : X ⟶ Y) :=
  { s : Y ⟶ X // s ≫ f = 𝟙 Y }

/-- Base change of a section s along a. -/
def sectionBC {X Y T : Scheme.{0}} {f : X ⟶ Y} (s : sectionsOf f) (a : T ⟶ Y) :
    T ⟶ pullback f a :=
  pullback.lift (a ≫ s.val) (𝟙 T) (by rw [Category.assoc, s.property]; simp)

def StrongBombieriLang : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (_ : (⊤ : IntermediateField ℚ K).FG)
    {X : Scheme.{0}} (π : X ⟶ sp K) [GeometricallyIntegral π] (_ : Projective π)
    (D : Set X) (hD : IsClosed D) (_ : D ≠ Set.univ) (_ : Pair π D)
    {K' : Type} [Field K'] [Algebra K K'] (_ : (⊤ : IntermediateField K K').FG),
    let good := (E π D)ᶜ
    let incl := spMap (algebraMap K K')
    -- (i)
    (D = ∅ → Set.Finite {x : sp K' ⟶ X | x ≫ π = incl ∧ Set.range x ⊆ good}) ∧
    -- (ii)
    ∀ {A : Type} [CommRing A] [Algebra.FiniteType ℤ A] [Algebra A K'] [IsFractionRing A K']
      {M : Scheme.{0}} (m : M ⟶ sp A) [IsSeparated m] [LocallyOfFiniteType m] [QuasiCompact m],
      let generic := spMap (algebraMap A K')
      let W : X.Opens := ⟨Dᶜ, hD.isOpen_compl⟩
      ∀ (e : pullback m generic ≅ pullback (W.ι ≫ π) incl),
        e.hom ≫ pullback.snd _ _ = pullback.snd _ _ →
        Set.Finite {s : sectionsOf m |
          Set.range (sectionBC s generic ≫ e.hom ≫ pullback.fst _ _ ≫ W.ι) ⊆ good}

/-! ### Setup

Further results to go with A, B, C; see `Setup` at the end.
-/

/-- For smooth proper integral varieties (in char zero). -/
structure LogFacts (π : X ⟶ sp k) : Prop where
  snc (D : X.IdealSheafData) : HasSimpleNormalCrossings D → HasNormalCrossings D
  empty : HasSimpleNormalCrossings (vanishing (X := X) ∅)
  empty_log (L : X.Modules) (h : Canonical π L) :
    Nonempty (logCanonicalBundle π (vanishing ∅) ≅ L)
  divisor (D : X.IdealSheafData) : HasNormalCrossings D →
    IsReduced D.subscheme ∧ IsEffectiveCartier D ∧ D = vanishing (D.support : Set X)
  geometric (D : X.IdealSheafData) : HasNormalCrossings D ↔ HasNormalCrossings (D.comap (proj π))
  canonical (D : X.IdealSheafData) (hD : HasNormalCrossings D) :
    IsLine (logCanonicalBundle π D) ∧
    ∀ L, IsLogCanonicalBundle π D L ↔ Nonempty (logCanonicalBundle π D ≅ L)

section Arithmetic
variable [NumberField k]

structure Reduces {π : X ⟶ sp k} (M : CountingModel π)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (x : Pt π F) : Prop where
  reduction (w : Primes F) (hw : Good M w) :
    ∃! y : sp (dvr w) ⟶ M.Y, spMap (dvr w).subtype ≫ y = x.val ≫ M.j
  finite (D : Set X) (h : IsClosed D) (hx : supp x.val ∉ D) :
    {w | Hit M D x w}.Finite

structure OrderFacts {π : X ⟶ sp k} {L : X.Modules} (m : Model π L) (b : StalkCoordinates L)
    {F : Type} [Field F] [NumberField F] [Algebra k F] (x : Pt π F) : Prop where
  extendsOne (w : Primes F) : ∃! y, Extends m x w y
  order (a : F) (ha : a ≠ 0) (w : Primes F) (n : ℤ) :
    IsOrder m b x w a n ↔ ord m b x w a = n
  finite (a : F) (ha : a ≠ 0) :
    Function.HasFiniteSupport fun w => ord m b x w a
  /-- Lattice interpretation: take the model line over Ov via y. Identify its generic
  fibre with the line over Kv coming from x. In coordinates this identification
  is multiplication by z. It's specified by taking model section values at y to the
  restricted values at x. Thus the lattice has basis z. Then a is uniformizer^ord
  times a lattice generator. -/
  lattice (w : Primes F) (y : sp (Ov w) ⟶ m.Y) (hy : Extends m x w y) (c : StalkCoordinates m.ext) :
    ∃ z : Kv w, z ≠ 0 ∧
      (∀ U (h : supp y ∈ U) (s : Γ(m.ext, U)), ∃ hx, z * ((value c s y h : Ov w) : Kv w) =
        algebraMap F (Kv w) (value b (restrictSection m s) x.val hx)) ∧
      ∀ a : F, a ≠ 0 → ∀ t, valV w t = WithZero.exp (-1) →
        ∃ u : Ov w, IsUnit u ∧
          algebraMap F (Kv w) a = t ^ ord m b x w a * (z * u)
  infinity (H : Hermitian π b) (w : InfinitePlace F)
      (σ : F →+* ℂ) (h : InfinitePlace.mk σ = w) (a : F) :
    H.scale (spMap w.embedding ≫ x.val) * ‖w.embedding a‖ =
      H.scale (spMap σ ≫ x.val) * ‖σ a‖

structure WeilFacts (π : X ⟶ sp k) (L : X.Modules) : Prop where
  model : ∃ m : Model π L, IsIntegral m.Y ∧ Flat m.base
  hermitian (b : StalkCoordinates L) : Nonempty (Hermitian π b)
  orders (m : Model π L) (b : StalkCoordinates L)
      {F : Type} [Field F] [NumberField F] [Algebra k F] (x : Pt π F) :
    OrderFacts m b x
  /-- Exact formula is independent of field and vector. -/
  exactHeight (m : Model π L) (b : StalkCoordinates L) (H : Hermitian π b) :
    ∃ f : X → ℝ, ∀ {F : Type} [Field F] [NumberField F] [Algebra k F]
      (x : Pt π F) (a : F), a ≠ 0 → formula m b H x a = f (supp x.val)
  height : ∃ f : AlgPt π → ℝ, Weil L f
  bounded (f g : AlgPt π → ℝ) : Weil L f → Weil L g → ∃ C : ℝ, ∀ x, |f x - g x| ≤ C
  iso (M : X.Modules) (e : L ≅ M) (f : AlgPt π → ℝ) : Weil L f → Weil M f

/-- For integral proper varieties over number fields. -/
structure ArithmeticFacts (π : X ⟶ sp k) : Prop where
  pointField (x : AlgPt π) : Nonempty (FieldOfDefinition x) ∧ Subsingleton (FieldOfDefinition x)
  supp_desc (x : AlgPt π) (P : FieldOfDefinition x) : supp P.desc.val = supp x.val
  model (S₀ : Finset (Primes k)) :
    ∃ M : CountingModel π, M.S₀ = S₀ ∧ IsIntegral M.Y ∧ Flat M.model
  reduces (M : CountingModel π)
      {F : Type} [Field F] [NumberField F] [Algebra k F] (x : Pt π F) : Reduces M x
  changeCount (M N : CountingModel π) (D : Set X) (h : IsClosed D) :
    ∃ C : ℝ, ∀ {F : Type} [Field F] [NumberField F] [Algebra k F]
      (x : Pt π F), supp x.val ∉ D → |count M D x - count N D x| ≤ C
  weil (L : X.Modules) (h : IsLine L) : WeilFacts π L

end Arithmetic

structure CurveFacts (X : Scheme.{0}) : Prop where
  finite (L : X.Modules) (h : IsLine L) (s : Γ(L, ⊤)) (hs : s ≠ 0) :
    (∀ x, mult L s x < ⊤) ∧ (Function.support (mult L s)).Finite ∧
      (∀ x, mult L s x ≠ 0 → IsClosed {x})
  degree_iff (L : X.Modules) (h : IsLine L) (d : ℤ) : IsDegree L d ↔ degree L = d
  section_deg (L : X.Modules) (h : IsLine L) (s : Γ(L, ⊤)) (hs : s ≠ 0) :
    degree L = zeros L s
  tensor_deg (L M : X.Modules) (h : IsLine L) (h' : IsLine M) :
    degree (tensor L M) = degree L + degree M
  iso (L M : X.Modules) (h : IsLine L) (e : L ≅ M) : degree L = degree M

/-- For integral projective varieties over algebraically closed fields of char zero. -/
structure NumericalFacts (X : Scheme.{0}) : Prop where
  curve : topologicalKrullDim X = 1 → CurveFacts X
  curves (L : X.Modules) (h : IsLine L) (a b : Curve X)
      (eq : Set.range a.i = Set.range b.i) :
    numClass L a = numClass L b
  num (L M : X.Modules) (h : IsLine L) (h' : IsLine M) :
    numClass (tensor L M) = numClass L + numClass M
  iso (L M : X.Modules) (h : IsLine L) (e : L ≅ M) :
    numClass L = numClass M
  finite_dim : FiniteDimensional ℝ (NOne X)

structure InfSupFacts (π : X ⟶ sp k) (D : Set X) (H : X.Modules) (t : ℝ) : Prop where
  pos : 0 < t
  genuine_inf : IsGLB (sSup '' samples π D H) t
  genuine_sup (S : Set ℝ) (h : S ∈ samples π D H) : IsLUB S (sSup S)
  independent {Y : Scheme.{0}} (i : Y ⟶ X) (hi : Tested π D i)
      {V V' : Scheme.{0}}
      (f : V ⟶ Y) (hf : Resolution (i ≫ π) (i ⁻¹' D) f)
      (g : V' ⟶ Y) (hg : Resolution (i ≫ π) (i ⁻¹' D) g) :
    sSup (slopes (logK (i ≫ π) (i ⁻¹' D) f) (pb (f ≫ i) H)) =
    sSup (slopes (logK (i ≫ π) (i ⁻¹' D) g) (pb (g ≫ i) H))

structure PairFacts (π : X ⟶ sp k) (D : Set X) : Prop where
  closed : IsClosed (E π D)
  ne_univ : E π D ≠ Set.univ
  subset : D ⊆ E π D
  geometric {K : Type} [Field K] [IsAlgClosed K]
      {Y : Scheme.{0}} {p : Y ⟶ sp K} {q : Y ⟶ X}
      {i : sp K ⟶ sp k} (h : IsPullback q p π i) :
    q ⁻¹' E π D = exceptionalUnion p (q ⁻¹' D)
  tau_valid (H : X.Modules) (h : IsLine H) (h' : Ample H)
      (hdim : 0 < topologicalKrullDim X) :
    InfSupFacts (geom π) (proj π ⁻¹' D) (pb (proj π) H) (slopeThreshold π D H)

/-- For geometrically integral projective varieties (char zero), proper closed D. -/
structure GeometricFacts (π : X ⟶ sp k) (D : Set X) : Prop where
  independent {V : Scheme.{0}} (f : V ⟶ X) (h : Resolution π D f) :
    GeneralType π D ↔ Big (f ≫ π) (logK π D f)
  pair_iff : Pair π D ↔ GeneralType π D
  baseChange {K : Type} [Field K]
      {Y : Scheme.{0}} {p : Y ⟶ sp K} {q : Y ⟶ X}
      {i : sp K ⟶ sp k} (h : IsPullback q p π i) :
    Pair p (q ⁻¹' D) ↔ Pair π D
  tau_iso (H H' : X.Modules) (h : IsLine H) (e : H ≅ H') :
    slopeThreshold π D H = slopeThreshold π D H'
  pair : Pair π D → PairFacts π D

structure LineFacts (X : Scheme.{0}) : Prop where
  coords (L : X.Modules) (h : IsLine L) : Nonempty (StalkCoordinates L)
  frame (L : X.Modules) (h : IsLine L) (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (s : Γ(L, U)), ∀ y hy, Generates L s y hy
  iso (L M : X.Modules) (e : L ≅ M) (h : IsLine L) : IsLine M
  pull {Y : Scheme.{0}} (f : Y ⟶ X) (L : X.Modules) (h : IsLine L) :
    IsLine (pb f L)
  tensor_line (L M : X.Modules) (h : IsLine L) (h' : IsLine M) :
    IsLine (tensor L M)
  powers (L : X.Modules) (h : IsLine L) (n : ℕ) :
    IsLine (tensorPow L n)
  divisor (D : X.IdealSheafData) (h : IsEffectiveCartier D) :
    ∃ L, ∀ M, LineOf D M ↔ Nonempty (L ≅ M)
  ideal (I : X.IdealSheafData) :
    (∀ x, x ∉ I.support ↔ idealAt I x = ⊤) ∧
      ∀ y, idealAt I (I.subschemeι y) = RingHom.ker (I.subschemeι.stalkMap y).hom

structure FibreFacts {L : X.Modules} (b : StalkCoordinates L)
    {R : Type} [CommRing R] [IsLocalRing R] (x : sp R ⟶ X) : Prop where
  coordinates :
    letI := (Scheme.stalkClosedPointTo x).hom.toAlgebra
    ∃ f : R ⊗[O (supp x)] stalk L (supp x) ≃ₗ[R] R,
      ∀ r a, f (r ⊗ₜ a) = r * Scheme.stalkClosedPointTo x (b _ a)
  unit {U : X.Opens} (s : Γ(L, U)) (h : supp x ∈ U) :
    Generates L s (supp x) h → IsUnit (value b s x h)
  natural {T : Type} [CommRing T] [IsLocalRing T] (i : R →+* T) [IsLocalHom i]
      {U : X.Opens} (s : Γ(L, U)) (h : supp x ∈ U) :
    ∃ h', value b s (spMap i ≫ x) h' = i (value b s x h)

/-- For proper integral X in characteristic zero. -/
structure VarietyFacts (π : X ⟶ sp k) : Prop where
  dim : ∃ d : ℕ, topologicalKrullDim X = d
  finite (L : X.Modules) (h : IsLine L) :
    letI := globals π L
    FiniteDimensional k Γ(L, ⊤)
  positivity (L M : X.Modules) (h : IsLine L) (e : L ≅ M) :
    (Big π L ↔ Big π M) ∧ (Ample L ↔ Ample M)
  log : Smooth π → LogFacts π

/-- For projective X in characteristic zero. -/
structure ProjectiveFacts (π : X ⟶ sp k) : Prop where
  proper : IsProper π
  relative {Y : Scheme.{0}} (f : Y ⟶ X) :
    Projective f ↔ Projective (f ≫ π)
  sub {Y : Scheme.{0}} (i : Y ⟶ X) [IsClosedImmersion i] : Projective (i ≫ π)
  geom_projective : Projective (geom π)
  proj_surjective : Surjective (proj π)
  integral_iff : GeometricallyIntegral π ↔ IsIntegral (pullback π (barMap k))
  alg_closed [IsAlgClosed k] [IsIntegral X] : GeometricallyIntegral π
  resolution [IsIntegral X] (D : Set X) (h : IsClosed D) (h' : D ≠ Set.univ) :
    ∃ (V : Scheme.{0}) (f : V ⟶ X), Resolution π D f ∧
      IsIso (f ∣_ (π.smoothLocus ⊓ ⟨_, h.isOpen_compl⟩))
  geometric [GeometricallyIntegral π] (D : Set X) (h : IsClosed D) (h' : D ≠ Set.univ) :
    GeometricFacts π D
  numerical [IsAlgClosed k] [IsIntegral X] : NumericalFacts X

/-- Guarantees and geometric results accompanying A,B,C. -/
structure Setup : Prop where
  variety {k : Type} [Field k] [CharZero k] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ sp k) [IsProper π] : VarietyFacts π
  arithmetic {k : Type} [Field k] [NumberField k] {X : Scheme.{0}} [IsIntegral X]
    (π : X ⟶ sp k) [IsProper π] : ArithmeticFacts π
  projective {k : Type} [Field k] [CharZero k] {X : Scheme.{0}}
    (π : X ⟶ sp k) (h : Projective π) : ProjectiveFacts π
  line (X : Scheme.{0}) : LineFacts X
  fibre {X : Scheme.{0}} {L : X.Modules} (b : StalkCoordinates L)
    {R : Type} [CommRing R] [IsLocalRing R] (x : sp R ⟶ X) : FibreFacts b x
  subvariety {X : Scheme.{0}} {Z : Set X} (hz : IsClosed Z) (hi : IsIrreducible Z) :
    ∃ (Y : Scheme.{0}) (i : Y ⟶ X), IsIntegral Y ∧ IsClosedImmersion i ∧ Set.range i = Z
  transport {k : Type} [Field k] [CharZero k] {X Y Y' V : Scheme.{0}} {π : X ⟶ sp k}
      {D : Set X} (hD : IsClosed D)
      {i : Y ⟶ X} {j : Y' ⟶ X} [IsIntegral Y] [IsIntegral Y']
      [IsClosedImmersion i] [IsClosedImmersion j] (h : Set.range i = Set.range j)
      {f : V ⟶ Y} (hf : Resolution (i ≫ π) (i ⁻¹' D) f) :
    ∃ f' : V ⟶ Y', f' ≫ j = f ≫ i ∧ Resolution (j ≫ π) (j ⁻¹' D) f'
  residue {F : Type} [Field F] [NumberField F] (w : Primes F) :
    Finite (IsLocalRing.ResidueField (dvr w)) ∧
    w.asIdeal.absNorm = Nat.card (IsLocalRing.ResidueField (dvr w))
  localization {F : Type} [Field F] [NumberField F] (w : Primes F) :
    ∃ _ : Algebra (𝓞 F) (dvr w),
      IsScalarTower (𝓞 F) (dvr w) F ∧
      IsLocalization.AtPrime (dvr w) w.asIdeal
  uniformizer {F : Type} [Field F] [NumberField F] (w : Primes F) :
    ∃ x, valV w x = WithZero.exp (-1)
  arch {F : Type} [Field F] [NumberField F] (w : InfinitePlace F) :
    ∃ _ : NormedAlgebra ℝ w.Completion, Module.finrank ℝ w.Completion = w.mult
  points_open {S T X : Scheme.{0}} (π : X ⟶ S) (U : X.Opens) (i : T ⟶ S) :
    Set.BijOn (· ≫ U.ι)
      {x : T ⟶ U.toScheme | x ≫ U.ι ≫ π = i}
      {x : T ⟶ X | x ≫ π = i ∧ Set.range x ⊆ U}
  generic_point {S T X A M : Scheme.{0}} (π : X ⟶ S) (W : X.Opens)
      (i : T ⟶ S) (m : M ⟶ A) (generic : T ⟶ A)
      (e : pullback m generic ≅ pullback (W.ι ≫ π) i)
      (he : e.hom ≫ pullback.snd _ _ = pullback.snd _ _) (s : sectionsOf m) :
    (sectionBC s generic ≫ e.hom ≫ pullback.fst _ _ ≫ W.ι) ≫ π = i

end OAI.NumberTheory.Vojta
