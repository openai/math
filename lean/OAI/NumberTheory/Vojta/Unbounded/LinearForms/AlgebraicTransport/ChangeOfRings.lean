module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Transport
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Reindexing
public import OAI.NumberTheory.ABC.Transport.Defs
public import Mathlib.RingTheory.Localization.Away.Basic
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Coefficients

/-!
# Changing rings in transport

* Extend WJ transports from integer masks over packets pulled back along
  reduction. In fact, over a prime field, every Witt mask has an integer
  representative, so simultaneous translations by any Witt mask are
  covered.
* Descend transports using masks over a localization between lists of
  algebraic integer masks. Restricting to sufficiently large primes, we
  can indeed reduce the intermediate masks.
-/

public section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport

open NumberField Filter HorizontalPacket OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Decoder OAI.LinearAlgebra

variable {d s : ℕ} [NeZero s] {ι κ : Type} [Fintype ι] [Fintype κ]
variable {P : Families d s} {h ℓ : ℝ} {D : ℕ}

section Integer

variable (K R : Type) [Field K] [CharZero K] [CommRing R] [Algebra (𝓞 K) R]
  {x y : ι → G d ℤ}

theorem Good.of_int {M : Matrix ι ι ℤ} (t : OAI.NumberTheory.ABC.Transport.Good P.onInt x y M h ℓ) :
    Good K P (Unitriangular.map (Int.castRingHom R) ∘ x) (Unitriangular.map (Int.castRingHom R) ∘ y)
      (M.map (Int.castRingHom _)) h ℓ := by
  constructor
  · intro _
    change ((Int.castRingHom (𝓞 K)).mapMatrix _).det ≠ 0
    rw [← RingHom.map_det, Int.coe_castRingHom]
    exact Int.cast_ne_zero.mpr t.det_ne
  · intro v i
    simpa [InfinitePlace.map_intCast, Int.norm_eq_abs] using t.row i
  filter_upwards [t.leaks] with p hp _ φ g
  have he : (M.map (Int.castRingHom _)).map (residue K φ) = OAI.NumberTheory.ABC.Transport.red p M := by
    ext i j
    simp [OAI.NumberTheory.ABC.Transport.red]
  obtain ⟨z, rfl⟩ := Unitriangular.map_surjective (cast_surjective p s) g
  have hc : φ.comp (Int.castRingHom R) = Int.castRingHom _ := Subsingleton.elim _ _
  rw [he]
  simp only [Function.comp_apply, ← Unitriangular.map_comp, hc, ← map_mul]
  exact hp z

theorem Trip.of_int (t : OAI.NumberTheory.ABC.Transport.Trip P.onInt x y h ℓ) :
    Trip K P (Unitriangular.map (Int.castRingHom R) ∘ x) (Unitriangular.map (Int.castRingHom R) ∘ y) h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, Good.of_int K R t⟩

theorem Ride.of_int (t : OAI.NumberTheory.ABC.Transport.Ride P.onInt x y h ℓ) :
    Ride K P (Unitriangular.map (Int.castRingHom R) ∘ x) (Unitriangular.map (Int.castRingHom R) ∘ y) h ℓ :=
  ⟨Trip.of_int K R t.forward, Trip.of_int K R t.backward⟩

/-- Integer transports over packets pulled back from Witt masks
give algebraic transports at the same costs. -/
theorem Shuttle.of_int {y : κ → G d ℤ} (t : OAI.NumberTheory.ABC.Transport.Shuttle P.onInt x y h ℓ D) :
    Shuttle K P (Unitriangular.map (Int.castRingHom R) ∘ x)
      (Unitriangular.map (Int.castRingHom R) ∘ y) h ℓ D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => Ride.of_int K R (t.ride hd hf hg)⟩

end Integer

section Localization

variable {K R : Type} [Field K] [CommRing R] [Algebra (𝓞 K) R]
  {x y : ι → G d (𝓞 K)}
  (u : 𝓞 K) (hu : u ≠ 0) [IsLocalization.Away u R]

include hu

theorem Good.delocalize {M : Matrix ι ι (𝓞 K)}
    (t : Good K P (Unitriangular.map (algebraMap (𝓞 K) R) ∘ x)
      (Unitriangular.map (algebraMap (𝓞 K) R) ∘ y) M h ℓ) :
    Good K P x y M h ℓ := by
  refine ⟨t.det_ne, t.row, ?_⟩
  filter_upwards [t.leaks, eventually_witt_isUnit hu s] with p hp hp' _ φ g
  obtain ⟨ψ, rfl⟩ : ∃ ψ : R →+* W p s (ZMod p), ψ.comp (algebraMap (𝓞 K) R) = φ :=
    ⟨_, IsLocalization.Away.lift_comp u (hp' φ)⟩
  exact hp ψ g

theorem Trip.delocalize
    (t : Trip K P (Unitriangular.map (algebraMap (𝓞 K) R) ∘ x)
      (Unitriangular.map (algebraMap (𝓞 K) R) ∘ y) h ℓ) :
    Trip K P x y h ℓ := by
  obtain ⟨_, t⟩ := t
  exact ⟨_, Good.delocalize u hu t⟩

theorem Ride.delocalize
    (t : Ride K P (Unitriangular.map (algebraMap (𝓞 K) R) ∘ x)
      (Unitriangular.map (algebraMap (𝓞 K) R) ∘ y) h ℓ) :
    Ride K P x y h ℓ :=
  ⟨Trip.delocalize u hu t.forward, Trip.delocalize u hu t.backward⟩

/-- Transports over a localization suffice. -/
theorem Shuttle.delocalize {y : κ → G d (𝓞 K)}
    (t : Shuttle K P (Unitriangular.map (algebraMap (𝓞 K) R) ∘ x)
      (Unitriangular.map (algebraMap (𝓞 K) R) ∘ y) h ℓ D) :
    Shuttle K P x y h ℓ D :=
  ⟨t.pos, t.left, t.right, fun hd hf hg => Ride.delocalize u hu (t.ride hd hf hg)⟩

end Localization

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport
