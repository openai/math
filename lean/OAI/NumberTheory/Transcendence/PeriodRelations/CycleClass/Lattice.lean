module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Crystalline.Basic
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.EtaleOrientation
public import Mathlib.RingTheory.WittVector.DiscreteValuationRing


@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass

universe u v w

open scoped TensorProduct

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]

namespace crysQ

/-- Crystalline coefficients, W(k)[1/p] (over perfect k). -/
abbrev K := FractionRing (WittVector p k)

abbrev incl := algebraMap (WittVector p k) (K p k)

lemma witt_charZero : CharZero (WittVector p k) := by
  let W := WittVector p k
  let f : W →+* k := WittVector.constantCoeff
  have prime : p.Prime := Fact.out
  obtain ⟨q,hq⟩ := CharP.exists W
  rcases CharP.char_is_prime_or_zero W q with h|rfl
  · have d : p ∣ q := (CharP.cast_eq_zero_iff k p q).mp (by
      rw [← map_natCast f, CharP.cast_eq_zero W q, map_zero])
    obtain e | rfl := (Nat.dvd_prime h).mp d
    · exact (prime.ne_one e).elim
    · exact (WittVector.p_nonzero p k (CharP.cast_eq_zero W p)).elim
  · exact CharP.charP_to_charZero W

lemma charZero : CharZero (K p k) := by
  have := witt_charZero p k
  infer_instance

end crysQ

/-- Rational crystalline cohomology. -/
abbrev crysQ := Crystalline.V.coh (crysQ.incl p k)

abbrev crysQ.c1 : (crysQ p k).C1 := Crystalline.V.C1 (crysQ.incl p k)

/-- Rational crystalline cycle class. -/
abbrev crysQ.cl : (crysQ p k).Cl := (crysQ p k).cycle (crysQ.c1 p k)

variable {k}

/-- Rational étale cycle class. -/
abbrev etaleQ.cl {ℓ : ℕ} [Fact ℓ.Prime] (z : EtBasis ℓ k) :
    (etaleQ k ℓ).Cl :=
  (etaleQ k ℓ).cycle (etaleQ.c1 z)

variable (X : SchFT k) (r : ℕ)

/-- The common quotient Λ. -/
abbrev Lambda := (X.Cycles r) ⧸ (crysQ.cl p k X r).ker

def toLambda : X.Cycles r →+ Lambda p X r :=
  QuotientAddGroup.mk' _

namespace CycleLattice

/-- `f` induced by `cl` via passage to Λ and extension of scalars. -/
def Induced {R : Type} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
    (cl : X.Cycles r →+ M)
    (f : (R ⊗[ℤ] Lambda p X r) →ₗ[R] M) : Prop :=
  ∀ Z, f (1 ⊗ₜ[ℤ] toLambda p X r Z) = cl Z

/-- After extension of scalars to R, the class map embeds Λ. -/
def Embeds (R : Type) [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
    (cl : X.Cycles r →+ M) : Prop :=
  ∃ f : (R ⊗[ℤ] Lambda p X r) →ₗ[R] M, Induced p X r cl f ∧ Injective f

structure Conclusion : Prop where
  ker {ℓ : ℕ} [Fact ℓ.Prime] (z : EtBasis ℓ k) :
    (etaleQ.cl z X r).ker = (crysQ.cl p k X r).ker
  free : Module.Free ℤ (Lambda p X r)
  finite : Module.Finite ℤ (Lambda p X r)
  etaleQ {ℓ : ℕ} [Fact ℓ.Prime] (z : EtBasis ℓ k) :
    Embeds p X r ℚ_[ℓ] (etaleQ.cl z X r)
  crysQ : Embeds p X r (crysQ.K p k) (crysQ.cl p k X r)
  large : ∃ N : ℕ, ∀ (ℓ : ℕ) [Fact ℓ.Prime] (_ : N < ℓ) (z : EtBasis ℓ k),
    -- split injection
    (∃ f : (ℤ_[ℓ] ⊗[ℤ] Lambda p X r) →ₗ[ℤ_[ℓ]] (etaleZ k ℓ).g X (2*r),
      Induced p X r (etaleZ.cl z X r) f ∧
      ∃ g : _ →ₗ[ℤ_[ℓ]] _, LeftInverse g f) ∧
    -- modulo every ℓ^a
    (∀ a : ℕ, Embeds p X r (ZMod (ℓ^a)) (etale.cl (z.atLevel a) X r))

end CycleLattice

class CycleLattice : Prop where
  corollary (p : ℕ) [Fact p.Prime]
    {k : Type} [Field k] [CharP k p] [IsAlgClosed k]
    (X : SchFT k) (hx : SP X) (r : ℕ) :
    CycleLattice.Conclusion p X r

/-! ### Completeness checks -/

lemma etBasis_nonempty_iff [IsAlgClosed k] (ℓ : ℕ) [Fact ℓ.Prime] :
    Nonempty (EtBasis ℓ k) ↔ ℓ ≠ p := by
  constructor
  · rintro ⟨z⟩ rfl
    exact z.ne_zero (CharP.cast_eq_zero k ℓ)
  · intro hl
    refine EtBasis.nonempty (fun h => hl ?_)
    exact ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Fact.out).mp
      ((CharP.cast_eq_zero_iff k p ℓ).mp h)).symm

variable (k) in
lemma crysQ.away [PerfectRing k p] :
    IsLocalization.Away (p : WittVector p k) (crysQ.K p k) := by
  refine (IsLocalization.iff_of_le_of_exists_dvd _ (nonZeroDivisors (WittVector p k))
    (powers_le_nonZeroDivisors_of_noZeroDivisors (WittVector.p_nonzero p k)) ?_).2 inferInstance
  intro x nx
  obtain ⟨m,u,rfl⟩ := WittVector.exists_eq_pow_p_mul' x (nonZeroDivisors.ne_zero nx)
  exact ⟨_, ⟨m,rfl⟩, ⟨↑u⁻¹, (Units.mul_inv_cancel_right ..).symm⟩⟩

lemma toLambda_surjective : Surjective (toLambda p X r) :=
  QuotientAddGroup.mk'_surjective _

namespace CycleLattice

variable {p X r} {R S : Type} [CommRing R] [CommRing S]
    {M : Type u} [AddCommGroup M] [Module R M]
    {N : Type v} [AddCommGroup N] [Module S N]

variable {cl : X.Cycles r →+ M}
    {f f' : (R ⊗[ℤ] Lambda p X r) →ₗ[R] M}

lemma Induced.tmul (hf : Induced p X r cl f) (a : R) (Z) :
    f (a ⊗ₜ[ℤ] toLambda p X r Z) = a • cl Z := by
  rw [← hf Z, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

lemma Induced.unique (hf : Induced p X r cl f) (hf' : Induced p X r cl f') :
    f = f' := by
  apply LinearMap.ext
  intro x
  induction x with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a x =>
    obtain ⟨Z,rfl⟩ := toLambda_surjective p X r x
    rw [hf.tmul, hf'.tmul]

abbrev changeCoeff (σ : R →+* S) :
    (R ⊗[ℤ] Lambda p X r) →ₗ[ℤ] (S ⊗[ℤ] Lambda p X r) :=
  σ.toAddMonoidHom.toIntLinearMap.rTensor _

lemma Induced.compat {cl' : X.Cycles r →+ N}
    {g : (S ⊗[ℤ] Lambda p X r) →ₗ[S] N}
    (hf : Induced p X r cl f) (hg : Induced p X r cl' g)
    {σ : R →+* S} (t : M →ₛₗ[σ] N) (e : ∀ Z, t (cl Z) = cl' Z) (x) :
    t (f x) = g (changeCoeff σ x) := by
  induction x with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a x =>
    obtain ⟨Z,rfl⟩ := toLambda_surjective p X r x
    rw [hf.tmul, map_smulₛₗ, e]
    exact (hg.tmul (σ a) Z).symm

variable [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime] {z : EtBasis ℓ k}

lemma Induced.compat_level [LocalEtaleClass] [Smooth X.π] {a : ℕ} {f g}
    (hf : Induced (R := ℤ_[ℓ]) p X r (etaleZ.cl z X r) f)
    (hg : Induced (R := ZMod (ℓ^a)) p X r (etale.cl (z.atLevel a) X r) g)
    (x) :
    etaleZ.level ℓ a X (2*r) (f x) = g (changeCoeff (PadicInt.toZModPow a) x) :=
  hf.compat hg _ (etaleZ.level_cl z X r a) x

lemma Induced.compat_toQ [RationalEtaleClasses] (hx : SP X) {f g}
    (hf : Induced (R := ℤ_[ℓ]) p X r (etaleZ.cl z X r) f)
    (hg : Induced (R := ℚ_[ℓ]) p X r (etaleQ.cl z X r) g)
    (x) :
    etaleZ.toQ ℓ X (2*r) (f x) = g (changeCoeff (algebraMap ℤ_[ℓ] ℚ_[ℓ]) x) :=
  hf.compat hg _ (RationalEtaleClasses.toQ_cl z X hx r) x

end CycleLattice

end OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass
