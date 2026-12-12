module

public import OAI.NumberTheory.Transcendence.MumfordTate.Companions.Spec
public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Scalar
public import OAI.NumberTheory.Transcendence.Arith.Local.Place
public import OAI.NumberTheory.Transcendence.Groups.Hodge.Defs

/-!
# Number field coefficients: specification

* Restriction of scalars, in coordinates.
* de Rham, crystalline conditions, labeled weights and Frobenius.
* Compatible polynomials.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Companions

open Matrix Groups
open Function (Injective Surjective Bijective)

variable {K k : IntermediateField ℚ ℂ}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

open Module Arith Arith.Local Deep Filter
variable {E : IntermediateField ℚ ℂ}
variable {d : Type} [DecidableEq d] [Fintype d]

/-! ## Restriction of scalars -/

variable (b : Basis d ℚ E)

/-- Multiplication matrix in expanded coordinates: multiplication on
each coefficient, in basis `b`. -/
def sco (n R : Type) [DecidableEq n] [CommRing R] [Algebra ℚ R] (e : E) :
    Matrix (n × d) (n × d) R :=
  .of fun i j => if i.1 = j.1 then algebraMap ℚ R (b.repr (e * b j.2) i.2) else 0

/-- Projection to the factor via one embedding. -/
def pick (n : Type) [DecidableEq n] {R : Type} [CommRing R] (l : E →+* R) :
    Matrix n (n × d) R :=
  .of fun i j => if i = j.1 then l (b j.2) else 0

/-- Restriction of scalars system for U: geometric system on
the expanded coordinates with coefficient action, inducing U
by projection. de Rham basis also required in expanded coordinates. -/
structure IsRes (geo : Pred K)
    (U : Fam (Tag K) n) (X : Sys K (n × d)) : Prop where
  geometric : geo X
  hom (e) : X.IsHom X (sco b n ℂ e)
  normalized (e) : X.dR X (sco b n ℂ e) = sco b n ℂ e
  projects : (tags X).Inter U (pick b n (algebraMap E ℂ))

/-- Characterization and universal property as right adjoint
to scalar extension (postcomposition with projection, on Hom). -/
structure ResAdequacy (geo : Pred K) : Prop where
  exists_iff {d n : FI} (b : Basis d ℚ E) (U : Fam (Tag K) n) :
    Obj geo E U ↔ ∃ X, IsRes b geo U X
  universal {d n m : FI} (b : Basis d ℚ E) {U : Fam (Tag K) n}
      {X} (hx : IsRes b geo U X) {Y : Sys K m} (hy : geo Y) :
    Set.BijOn (fun f => pick b n (algebraMap E ℂ) * f)
      {f | (tags Y).IsHom ⊥ (tags X) f} {f | (tags Y).IsHom E U f}

/-- Global de Rham filtration step of X, in K coordinates. -/
def deRVectors (X : Sys K n) (i : ℤ) : Set (n → K) :=
  {v | algebraMap K ℂ ∘ v ∈ X.FdR RI.hod i}

variable {p : Nat.Primes}

/-- Global de Rham filtration step via the two labels.
The coordinates after scalar extension along K⊗E→Qpbar are
simply given by pick. -/
def globalStep (X : Sys K (n × d)) (τ : K →+* Qpbar p)
    (l : E →+* Qpbar p) (i : ℤ) : Submodule (Qpbar p) (n → Qpbar p) :=
  Submodule.span _ ((fun v => pick b n l *ᵥ (τ ∘ v)) '' deRVectors X i)


/-! ## Local coefficient and period rings

As usual for coefficients Qpbar, use ordinary tensor products of
the period rings with coefficients over Qp. Galois, Frobenius
act trivially on coefficients.
-/

open scoped TensorProduct

/-- The Galois action in Qpbar coordinates. -/
def V (U : Fam (Tag K) n) (j : Idn p) (g : GK K) : Matrix n n (Qpbar p) :=
  (U.realize j g).val.map j.symm

section

variable {q : ℕ} [Fact q.Prime]
variable {B C : Type} [CommRing B] [CommRing C] [Algebra ℚ_[q] B] [Algebra ℚ_[q] C]

abbrev PE (q : ℕ) [Fact q.Prime] (B : Type) [CommRing B] [Algebra ℚ_[q] B] :=
  Qpbar q ⊗[ℚ_[q]] B

def peMap (f : B →ₐ[ℚ_[q]] C) : PE q B →ₐ[Qpbar q] PE q C :=
  Algebra.TensorProduct.map (.id _ _) f

def eval₂ (τ : B →ₐ[ℚ_[q]] Qpbar q) : PE q B →ₐ[Qpbar q] Qpbar q :=
  Algebra.TensorProduct.lift (.id _ _) τ fun _ _ => Commute.all ..

/-- Transport from D-coordinates to period-module coordinates. -/
def fromD (s : C →ₐ[ℚ_[q]] B) (M : Matrix n n (PE q B)) (x : n → PE q C) :
    n → PE q B :=
  M *ᵥ (peMap s ∘ x)

variable (ι : qbar →+* Qpbar q)
    (r : GK K → Matrix n n (Qpbar q))

def InvariantVec (act : GQp q → B →ₐ[ℚ_[q]] B)
    (v : n → PE q B) : Prop :=
  ∀ g : localGal K ι, (r (resK K ι g)).map (algebraMap (Qpbar q) _) *ᵥ
    (peMap (act g.val) ∘ v) = v

/-- Explicit admissibility: a frame of the invariant module
over Qpbar ⊗ Kv, also a frame after scalar extension to Qpbar ⊗ B. -/
structure AdmissibleFrame (act : GQp q → B →ₐ[ℚ_[q]] B)
    (s : localField K ι →ₐ[ℚ_[q]] B) (M : Matrix n n (PE q B)) : Prop where
  unit : IsUnit M
  inj : Injective (fromD s M)
  invariant_iff (v) : InvariantVec ι r act v ↔ ∃ x, fromD s M x = v

def dScalar (K : IntermediateField ℚ ℂ) : localField K ι →ₐ[ℚ_[q]] BD q :=
  IsScalarTower.toAlgHom ..

def DRFrame (M : Matrix n n (PE q (BD q))) : Prop :=
  AdmissibleFrame ι r (fun g => (BD.act g).toAlgHom) (dScalar ι K) M

/-- Extended filtration. -/
def filPlus (q : ℕ) [Fact q.Prime] (i : ℤ) : Submodule (Qpbar q) (PE q (BD q)) :=
  Submodule.span _ {x | ∃ y ∈ BD.fil q i, (1 : Qpbar q) ⊗ₜ[ℚ_[q]] y = x}

/-- Step on D_dR after extension of scalars along label τ, in the frame. -/
def localStep (M : Matrix n n (PE q (BD q)))
    (τ : localField K ι →ₐ[ℚ_[q]] Qpbar q) (i : ℤ) :
    Submodule (Qpbar q) (n → Qpbar q) :=
  Submodule.span _ ((fun x => eval₂ τ ∘ x) ''
    {x | ∀ a, fromD (dScalar ι K) M x a ∈ filPlus q i})

/-- Crystal frame and q_v Frobenius matrix in this frame. -/
structure CrFrame (hu : localField K ι ≤ unram q)
    (M : Matrix n n (PE q (BC q)))
    (F : Matrix n n (PE q (localField K ι))) : Prop where
  frame : AdmissibleFrame ι r (fun g => (BC.act g).toAlgHom) (BC.scalar hu) M
  frob (x) : peMap (BC.φ ^ resDeg K ι) ∘ fromD (BC.scalar hu) M x =
    fromD (BC.scalar hu) M (F *ᵥ x)

end

/-! ## Conclusions -/

variable [NumberField K] (U : Fam (Tag K) n)

/-- de Rham with all labels: equality of filtration steps in suitable
coordinates on D_dR, thus in particular equality of all associated
graded dimensions (weights via filtration as in §J.3). -/
def WithLabels (X : Sys K (n × d)) (ι : qbar →+* Qpbar p) (j : Idn p) : Prop :=
  ∃ M, DRFrame ι (V U j) M ∧ ∀ τ i, localStep (K:=K) ι M τ i =
    globalStep b X (τ.toRingHom.comp (toLocal K ι)) (j.coeff E) i

/-- Common polynomial including the crystalline Frobenius. -/
structure Common (ι : qbar →+* Qpbar p) (D : Polynomial E) : Prop where
  away {ℓ} (hne : ℓ ≠ p) (j : Idn ℓ) :
    Unram (U.realize j) ι ∧ ∀ g, IsGeoFrobK K ι g →
      (V U j g).charpolyRev = D.map (j.coeff E)
  crystalline (j : Idn p) :
    ∃ hu M F, CrFrame ι (V U j) hu M F ∧
      F.charpolyRev = D.map ((algebraMap (Qpbar p) _).comp (j.coeff E))

structure CoeffConclusions (geo : Pred K) (E : IntermediateField ℚ ℂ) : Prop where
  res : ResAdequacy (E:=E) geo
  labels {d n : FI} (b : Basis d ℚ E) {U : Fam (Tag K) n}
      {X} (hx : IsRes b geo U X) {p} (ι) (j : Idn p) :
    WithLabels b U X ι j
  polynomials {n : FI} {U : Fam (Tag K) n} (hu : Obj geo E U) :
    ∀ᶠ v : FinPlace K in cofinite, ∃ D : Polynomial E,
      ∀ ι : qbar →+* Qpbar v.resPrime, finPlace K ι = v →
        Common (p:=v.resPrime) U ι D

end OAI.NumberTheory.Transcendence.MumfordTate.Companions
