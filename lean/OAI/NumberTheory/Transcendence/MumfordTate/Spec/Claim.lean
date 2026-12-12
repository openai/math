module

public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Arch
public import OAI.NumberTheory.Transcendence.Deep.Artin.BET
public import OAI.NumberTheory.Transcendence.Deep.Et.Along
public import OAI.NumberTheory.Transcendence.Geo.Along.Betti
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import OAI.NumberTheory.Transcendence.Groups.Representation.Defs
public import OAI.NumberTheory.Transcendence.Groups.Group.Model
public import OAI.NumberTheory.Transcendence.Arith.Local.StdEmb
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.KrullTopology

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Matrix

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec.Claim

open Groups Arith.Local

local instance primeFact (p : Nat.Primes) : Fact (Nat.Prime p) := ⟨p.2⟩

variable {K L : Type} [Field K] [Field L] [Algebra K L]
variable {s : K →+* ℂ}
variable {n : Type} [DecidableEq n] [Fintype n]

/-- Galois matrices of cohomology, in Betti coordinates under comparison. -/
def Represents {Y : SchFT K} {i : ℤ} (r : (Cell.single Y).Frames s i n)
    (t : L →+* ℂ) (p : Nat.Primes) (ρ : Gal(L/K) →* GL n ℚ_[p]) : Prop :=
  ∃ h : (Sp.map (algebraMap K L)).pt (Sp.pt t) = Sp.pt s,
  ∀ (Z : SchFT L) (f : Z.X ⟶ Y.X) (pb : IsPullback f Z.π Y.π (Sp.map (algebraMap K L))),
  ∃ b : Module.Basis n ℚ_[p] ((Cell.single Z).ET p i),
    (∀ j, b j = (Cell.single Z).BET (Sp.pt t) p i
      ((Cell.Along.single _ f pb.w).pullB ℚ i h (r.b j))) ∧
    (∀ τ, ∃ g : Z.X ⟶ Z.X, ∃ hg : g ≫ Z.π = Z.π ≫ Sp.map (τ : Gal(L/K)).toRingHom,
      g ≫ f = f ∧
      (ρ τ).val = LinearMap.toMatrix b b ((Cell.Along.single _ g hg).pullET p i))

local instance padicAlgebra (p : Nat.Primes) : Algebra ℚ_[p] ℂ := (stdEmb p).toAlgebra

/-- Semisimplicity, inclusion and (conditional on `eq`) equality. -/
def Success (eq : Prop) (M : MHS n) (p : Nat.Primes) (ρ : Gal(L/K) →* GL n ℚ_[p]) : Prop :=
  Continuous ρ ∧ (toRep ρ).IsSemisimpleRepresentation ∧
    ∃ G H : Subgroup (GL n ℂ),
      (G : Set (GL n ℂ)) = zClosureOver ℚ_[p] (Set.range fun τ =>
        GeneralLinearGroup.map (stdEmb p) (ρ τ)) ∧
      H = zIdentityComponent G ∧
      ZClosed (H : Set (GL n ℂ)) ∧ DefinedOver ℚ_[p] (H : Set (GL n ℂ)) ∧
      M.mt ≤ H ∧ (eq → M.mt = H) ∧
      ∀ (A : Type) [CommRing A] [Algebra ℚ_[p] A] [Algebra ℚ A],
        modelPoints ℚ (M.mt : Set (GL n ℂ)) A ⊆ modelPoints ℚ_[p] (H : Set (GL n ℂ)) A ∧
        (eq → modelPoints ℚ (M.mt : Set (GL n ℂ)) A = modelPoints ℚ_[p] (H : Set (GL n ℂ)) A)

/-- Conclusions at an embedding, for any finite sum. -/
def Conclusions (eq : Prop) (s : K →+* ℂ) : Prop :=
  ∀ (ι : Type) [DecidableEq ι] [Fintype ι] (n : ι → Type)
    [∀ i, DecidableEq (n i)] [∀ i, Fintype (n i)]
    (Y : ι → SchFT K), (∀ i, Smooth (Y i).π) → (∀ i, IsProjective (Y i).π) →
  ∀ (d : ι → ℤ) (r : ∀ i, (Cell.single (Y i)).Frames s (d i) (n i)),
  ∃ M : MHS (Σ i, n i),
    (∀ w v, v ∈ M.W w ↔ ∀ i, (fun j => v ⟨i, j⟩) ∈ ((r i).arch ⊤).W id w) ∧
    (∀ a v, v ∈ M.F a ↔ ∀ i, (fun j => v ⟨i, j⟩) ∈ ((r i).arch ⊤).F id a) ∧
    ∀ (L : Type) [Field L] [Algebra K L] [IsAlgClosure K L] (t : L →+* ℂ),
      t.comp (algebraMap K L) = s →
    ∀ p : Nat.Primes,
      ∃ (ρ : ∀ i, Gal(L/K) →* GL (n i) ℚ_[p]) (σ : Gal(L/K) →* GL (Σ i, n i) ℚ_[p]),
        (∀ i, Represents (r i) t p (ρ i)) ∧
        (∀ τ, (σ τ).val = blockDiagonal' (fun i => (ρ i τ).val)) ∧
        Success eq M p σ

open scoped TensorProduct

variable {k : Type} [Field k] [Algebra k K] [Algebra k ℂ]

/-- Complex point from an embedding, on an affine model. -/
def Induces (A : Subalgebra k K) (s : K →ₐ[k] ℂ) (x : ℂ ⊗[k] A →ₐ[ℂ] ℂ) : Prop :=
  ∀ a : A, x (1 ⊗ₜ a) = s a

/-- Very general embeddings on the model. -/
def GenericOn (A : Subalgebra k K) (P : (K →+* ℂ) → Prop) : Prop :=
  IsDomain (ℂ ⊗[k] A) ∧
  Algebra.FiniteType ℂ (ℂ ⊗[k] A) ∧
  (∀ s, ∃! x, Induces A s x) ∧
  ∃ E : Set (Ideal (ℂ ⊗[k] A)), E.Countable ∧
    (∀ I ∈ E, I.IsPrime ∧ I ≠ ⊥) ∧
    (∃ x : ℂ ⊗[k] A →ₐ[ℂ] ℂ, ∀ I ∈ E, ¬ I ≤ RingHom.ker x) ∧
    ∀ x : ℂ ⊗[k] A →ₐ[ℂ] ℂ, (∀ I ∈ E, ¬ I ≤ RingHom.ker x) →
      (∃ s, Induces A s x) ∧
      (∀ s, Induces A s x → P s.toRingHom)

abbrev constants (K : Type) [Field K] [CharZero K] := algebraicClosure ℚ K

/-- Specialization corollary, at a field K. -/
structure FieldCase (K : Type) [Field K] [CharZero K] : Prop where
  constants_finite : FiniteDimensional ℚ (constants K)
  model : ∃ A : Subalgebra (constants K) K, A.FG ∧ IsFractionRing A K
  embeds : Nonempty (K →+* ℂ)
  extends_closure (s : K →+* ℂ) (L : Type) [Field L] [Algebra K L] [IsAlgClosure K L] :
    ∃ t : L →+* ℂ, t.comp (algebraMap K L) = s
  support (s : K →+* ℂ) (Y : SchFT K) :
    {d | ¬ Subsingleton ((Cell.single Y).HB (Sp.pt s) ℚ d)}.Finite
  everywhere (s : K →+* ℂ) : Conclusions False s
  same_zero (s : K →+* ℂ) (Y : SchFT K) (hs : Smooth Y.π) (hp : IsProjective Y.π)
    (L : Type) [Field L] [Algebra K L] [IsAlgClosure K L]
    (Z : SchFT L) (f : Z.X ⟶ Y.X) (pb : IsPullback f Z.π Y.π (Sp.map (algebraMap K L)))
    (p : Nat.Primes) (d : ℤ) :
    Subsingleton ((Cell.single Y).HB (Sp.pt s) ℚ d) ↔
    Subsingleton ((Cell.single Z).ET p d)
  very_general [Algebra (constants K) ℂ] (A : Subalgebra (constants K) K) :
    A.FG → IsFractionRing A K → GenericOn A (Conclusions True)

/-- Specialization corollary. -/
structure Theorem : Prop where
  frames : Cell.Frames.Existence
  field (K : Type) [Field K] [CharZero K] : (⊤ : IntermediateField ℚ K).FG → FieldCase K

end OAI.NumberTheory.Transcendence.MumfordTate.Spec.Claim
