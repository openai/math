module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Actual
public import OAI.NumberTheory.Transcendence.Geo.Proj.Defs
public import OAI.NumberTheory.Transcendence.Groups.Representation.Defs

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Matrix

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Groups Arith.Local

variable {K : Type} [Field K]

/-- Basic systems: cohomology of smooth projective schemes. -/
def Primitive (s : K →+* ℂ) : RSys.Pred ⊤ (LI s) :=
  fun ⦃n⦄ _ _ X => ∃ (Y : SchFT K), Smooth Y.π ∧ IsProjective Y.π ∧
    ∃ (i : ℤ) (r : (Cell.single Y).Frames s i n), X = r.lens

/-- Generated from cohomology of smooth projective schemes. -/
abbrev Generated (s : K →+* ℂ) := (Primitive s).Generate

variable {s : K →+* ℂ} {n : Type} [DecidableEq n] [Fintype n]

local instance (p : Nat.Primes) : Fact (Nat.Prime p) := ⟨p.2⟩

variable {L : Type} [Field L] [Algebra K L]

/-- Read the slots via the restriction homomorphism
from automorphisms of ℂ to Galois (to be used when t extends s). -/
def Reads (X : Lens s n) (p : Nat.Primes) (t : L →+* ℂ)
    (ρ : Gal(L/K) →* GL n ℚ_[p]) : Prop :=
  ∀ (σ : GalAt s) (τ : Gal(L/K)), (∀ x, σ.val (t x) = t (τ x)) →
    X.T (.et p σ) = GeneralLinearGroup.map (stdEmb p) (ρ τ)


/-- Galois acts by pullback on a geometric fiber cell. -/
def galoisAlong {A : Cell (SchFT K)} {B : Cell (SchFT L)}
    {f : B.Along A (Sp.map (algebraMap K L))} (hf : f.IsCart) (τ : Gal(L/K)) :
    B.Along B (Sp.map τ.toRingHom) :=
  hf.lift f _ (by rw [← Sp.map_comp]; exact congrArg Sp.map (RingHom.ext τ.commutes))

/-- On an arbitrary cohomological lens, any reading is exactly Galois action
on étale cohomology in the compared basis. -/
def ExactAt {A : Cell (SchFT K)} {i : ℤ} (r : A.Frames s i n) (p : Nat.Primes)
    (t : L →+* ℂ) (ρ : Gal(L/K) →* GL n ℚ_[p]) : Prop :=
  ∀ (B : Cell (SchFT L)) (f : B.Along A (Sp.map (algebraMap K L))) (hf : f.IsCart)
    (ht : (Sp.map (algebraMap K L)).pt (Sp.pt t) = Sp.pt s),
    ∃ b : Module.Basis n ℚ_[p] (B.ET p i),
    (∀ j, b j = f.etLift p i ht (r.b j)) ∧
    ∀ τ, (ρ τ).val = LinearMap.toMatrix b b ((galoisAlong hf τ).pullET p i)

def Readable (X : Lens s n) : Prop :=
  ∀ (p : Nat.Primes) (L : Type) [Field L] [Algebra K L] [IsAlgClosure K L] (t : L →+* ℂ),
    t.comp (algebraMap K L) = s → ∃ ρ, Reads X p t ρ ∧ Continuous ρ


/-- Semisimplicity of the absolute Galois representation at every prime. -/
def SemisimpleAbsolute (X : Lens s n) : Prop :=
  ∀ (p : Nat.Primes) (L : Type) [Field L] [Algebra K L] [IsAlgClosure K L] (t : L →+* ℂ),
    t.comp (algebraMap K L) = s → ∀ ρ, Reads X p t ρ →
    (toRep ρ).IsSemisimpleRepresentation

/-- A family of proper hypersurfaces in transcendence-basis coordinates. -/
def Avoid {r : ℕ} (E : Set (MvPolynomial (Fin r) ℂ)) (x : Fin r → ℂ) : Prop :=
  ∀ p ∈ E, p.eval x ≠ 0

/-- A basis for specifying "very general". -/
abbrev TBasis [CharZero K] {r : ℕ} (x : Fin r → K) : Prop :=
  IsTranscendenceBasis ℚ x

/-- Outside a countable union of proper complex closed subvarieties,
in coordinates of a transcendence basis (any basis). -/
def VeryGeneral [CharZero K] (P : (K →+* ℂ) → Prop) : Prop :=
  ∀ (r : ℕ) (x : Fin r → K), TBasis x →
    ∃ E : Set (MvPolynomial (Fin r) ℂ), E.Countable ∧ 0 ∉ E ∧
    ∀ s : K →+* ℂ, Avoid E (s ∘ x) → P s


open scoped TensorProduct in
/-- Interpretation of very general on any integral affine model over ℚ:
outside the zero loci of countably many regular functions on the complex
base change (each a non-zero-divisor), all complex points come from embeddings,
and all such embeddings satisfy the predicate. -/
def OnModel [CharZero K] (P : (K →+* ℂ) → Prop) : Prop :=
  ∀ (A : Subalgebra ℚ K), IsFractionRing A K →
    ∃ E : Set (ℂ ⊗[ℚ] A), E.Countable ∧ (∀ e ∈ E, e ∈ nonZeroDivisors _) ∧
      ∀ x : ℂ ⊗[ℚ] A →ₐ[ℂ] ℂ, (∀ e ∈ E, x e ≠ 0) →
      (∃ s : K →+* ℂ, ∀ a : A, s a = x (1 ⊗ₜ a)) ∧
      (∀ s : K →+* ℂ, (∀ a : A, s a = x (1 ⊗ₜ a)) → P s)

/-- Ingredients ensuring applicability of `VeryGeneral`. -/
structure ManyEmbeddings (K : Type) [Field K] [CharZero K] : Prop where
  model : ∃ A : Subalgebra ℚ K, A.FG ∧ IsFractionRing A K
  tbasis : ∃ (r : ℕ) (x : Fin r → K), TBasis x
  exists_embedding (r : ℕ) (x : Fin r → K) (hx : TBasis x)
      (E : Set (MvPolynomial (Fin r) ℂ)) (Ec : E.Countable) (E0 : 0 ∉ E) :
    ∃ s : K →+* ℂ, Avoid E (s ∘ x)
  onModel (P : (K →+* ℂ) → Prop) : VeryGeneral P → OnModel P


/-- Restriction Gal(ℂ/s(K)) → Gal(L/K). -/
def Restriction (s : K →+* ℂ) (L : Type) [Field L] [Algebra K L] : Prop :=
  (∃ t : L →+* ℂ, t.comp (algebraMap K L) = s) ∧
  (∀ t : L →+* ℂ, t.comp (algebraMap K L) = s →
    ∃ res : GalAt s →* Gal(L/K), Function.Surjective res ∧
      ∀ σ x, σ.val (t x) = t (res σ x))

/-- Semisimplicity and inclusion, with realization. -/
structure Valid (X : Lens s n) : Prop where
  mhs : X.IsMHS LI.hod
  reads : Readable X
  semisimple : EtSemisimple X
  absolute : SemisimpleAbsolute X
  contained : Contained X

/-- Fieldwise specialization assertions. -/
structure Assertions (K : Type) [Field K] [CharZero K] : Prop where
  manyEmbeddings : ManyEmbeddings K
  restriction (s : K →+* ℂ)
    (L : Type) [Field L] [Algebra K L] [IsAlgClosure K L] : Restriction s L
  exactAt {A : Cell (SchFT K)} {s : K →+* ℂ} {i : ℤ} {n : Type} [DecidableEq n] [Fintype n]
    (r : A.Frames s i n)
    (p : Nat.Primes) (L : Type) [Field L] [Algebra K L] [IsAlgClosure K L] (t : L →+* ℂ)
    (ht : t.comp (algebraMap K L) = s) {ρ} :
    Reads r.lens p t ρ → ExactAt r p t ρ
  valid (s : K →+* ℂ) {n : Type} [DecidableEq n] [Fintype n] (X : Lens s n) :
    Generated s X → Valid X

  compared : VeryGeneral (fun s : K →+* ℂ =>
    ∀ {n : Type} [DecidableEq n] [Fintype n] (X : Lens s n), Generated s X → Compared X)

/-- Specialization theorem, including equality at very general embeddings,
simultaneously for all primes and all generated lenses. -/
structure Specialization : Prop where
  frames : Cell.Frames.Existence
  assertions (K : Type) [Field K] [CharZero K] [Algebra.EssFiniteType ℚ K] : Assertions K

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
