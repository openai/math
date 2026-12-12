module

public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! # Adic bound on coefficients of power series

Coefficient estimate and boxes of small multiindices for the frame and diamond jet arguments.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Volume.Growth
open MvPowerSeries

variable {J R : Type*} [CommRing R]

/-- If `f` is adically deep (assigning order one to variables and elements of `I`),
its low coefficients are `I`-adically small. -/
theorem mem_ideal_pow_coeff (I : Ideal R) {f : MvPowerSeries J R} {n : ℕ}
    (h : f ∈ (I.comap constantCoeff)^n) (a : J →₀ ℕ) :
    coeff a f ∈ I ^ (n - Finsupp.degree a) := by
  classical
  induction n generalizing f a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ] at h
    refine Submodule.smul_induction_on h ?_ (fun x y hx hy => ?_)
    · intro x hx y hy
      rw [smul_eq_mul, coeff_mul]
      refine sum_mem fun i hi => ?_
      rw [← Finset.mem_antidiagonal.mp hi, map_add]
      have hy' : coeff i.2 y ∈ I ^ (1 - Finsupp.degree i.2) := by
        by_cases e : i.2 = 0
        · rw [e, map_zero, Nat.sub_zero, pow_one, coeff_zero_eq_constantCoeff]
          exact hy
        · have := mt (Finsupp.degree_eq_zero_iff _).mp e
          simp [show 1 - Finsupp.degree i.2 = 0 by omega]
      have hxy := Ideal.mul_mem_mul (ih hx i.1) hy'
      rw [← pow_add] at hxy
      exact Ideal.pow_le_pow_right (by omega) hxy
    · rw [map_add]; exact add_mem hx hy

/-- Lift a linear map through a quotient of an algebra. -/
def linLift {A M : Type*} [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
    (I : Ideal A) (f : A →ₗ[R] M) (hf : ∀ a ∈ I, f a = 0) : (A ⧸ I) →ₗ[R] M :=
  (I.restrictScalars R).liftQ f (fun _ h => hf _ h)

theorem linLift_mk {A M : Type*} [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]
    (I : Ideal A) (f : A →ₗ[R] M) (hf) (a : A) :
    linLift I f hf (Ideal.Quotient.mk _ a) = f a := rfl

variable [Fintype J] {n k : ℕ}

def multi (a : J → Fin n) : J →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j => (a j).val)

theorem multi_apply (a : J → Fin n) (j) : multi a j = (a j).val := rfl

theorem multi_le {a b : J → Fin n} : multi a ≤ multi b ↔ a ≤ b := Iff.rfl

theorem multi_injective : Function.Injective (multi : (J → Fin n) → _) :=
  fun _ _ e => le_antisymm (multi_le.mp e.le) (multi_le.mp e.ge)

theorem degree_multi (a : J → Fin n) :
    Finsupp.degree (multi a) ≤ Fintype.card J * n := by
  rw [Finsupp.degree_eq_sum]
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (f := multi a) (g := fun _ => n) (fun j _ => (a j).isLt.le)

/-- The quotient by a power of the adic ideal. -/
abbrev Jet (J : Type*) (I : Ideal R) (k : ℕ) :=
  MvPowerSeries J R ⧸ ((I.comap constantCoeff)^k)

variable (n) in
/-- From a jet at precision `k`, read a box of coefficients to specified precision. -/
def box (I L : Ideal R) (h : I ^ (k - Fintype.card J * n) ≤ L) :
    Jet J I k →ₗ[R] ((J → Fin n) → (R ⧸ L)) :=
  LinearMap.pi (fun a =>
    linLift _ ((Submodule.mkQ L).comp (coeff (multi a))) (by
      intro f hf
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      exact h (Ideal.pow_le_pow_right (Nat.sub_le_sub_left (degree_multi a) k)
        (mem_ideal_pow_coeff I hf (multi a)))))

theorem box_apply (I L : Ideal R) (h : I ^ (k - Fintype.card J * n) ≤ L)
    (f : MvPowerSeries J R) (a : J → Fin n) :
    box n I L h (Ideal.Quotient.mk _ f) a = Ideal.Quotient.mk _ (coeff (multi a) f) := rfl

theorem box_surjective (I L : Ideal R) (h : I ^ (k - Fintype.card J * n) ≤ L) :
    Function.Surjective (box (k := k) (J := J) n I L h) := by
  intro y
  choose z hz using fun a => Ideal.Quotient.mk_surjective (y a)
  let f : MvPowerSeries J R := Function.extend multi z 0
  refine ⟨Ideal.Quotient.mk _ f, funext fun a => ?_⟩
  rw [box_apply, show coeff (multi a) f = z a from multi_injective.extend_apply z 0 a, hz]

theorem length_pi (M : Type*) [AddCommGroup M] [Module R M] :
    Module.length R (J → M) = Fintype.card J * Module.length R M := by
  rw [Module.length_pi_of_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

variable {O T : Type*} [CommRing O] [CommRing T] [Algebra O R] [Algebra O T]

theorem length_quotient_le (f : R →ₐ[O] T) (hf : Function.Surjective f)
    {I : Ideal R} {L : Ideal T} (h : I ≤ L.comap f) :
    Module.length O (T ⧸ L) ≤ Module.length O (R ⧸ I) := by
  apply Module.length_le_of_surjective (Ideal.quotientMapₐ L f h).toLinearMap
  exact Ideal.quotientMap_surjective (f := f.toRingHom) (H := h) hf

open IsLocalRing

variable [IsLocalRing R] [IsLocalRing T]

/-- Passing a frame surjection to module lengths on adic quotients.
An additional ideal `I` can be imposed as long as it lies in the kernel. -/
theorem frame
    (f : R →ₐ[O] MvPowerSeries J T) (hf : Function.Surjective f)
    (I : Ideal R) (hI : I ≤ RingHom.ker f)
    {d : ℕ} (hk : d + Fintype.card J * n ≤ k) :
    (n : ℕ∞) ^ Fintype.card J * Module.length O (T ⧸ (maximalIdeal T)^d)
      ≤ Module.length O (R ⧸ (I ⊔ maximalIdeal R ^ k)) := by
  classical
  have h : maximalIdeal T ^ (k - Fintype.card J * n) ≤ maximalIdeal T ^ d :=
    Ideal.pow_le_pow_right (by omega)
  have lo := Module.length_le_of_surjective ((box (k := k) (J := J) n _ _ h).restrictScalars O)
    (box_surjective _ _ h)
  rw [length_pi, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow] at lo
  refine lo.trans (length_quotient_le f hf (sup_le ?_ ?_))
  · intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker.mp (hI hx)]
    exact zero_mem _
  · have : ((maximalIdeal T).comap (constantCoeff (σ := J))).IsMaximal :=
      Ideal.comap_isMaximal_of_surjective _ (fun a => ⟨C a, rfl⟩)
    rw [← eq_maximalIdeal (Ideal.comap_isMaximal_of_surjective f hf
      (K := (maximalIdeal T).comap constantCoeff))]
    exact Ideal.le_comap_pow _ _

end OAI.NumberTheory.Transcendence.Modularity.Volume.Growth
