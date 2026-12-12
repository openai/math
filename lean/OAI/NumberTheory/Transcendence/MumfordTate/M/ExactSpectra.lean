module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactPuncture
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Winding spectra and unipotence
-/

@[expose] public section
noncomputable section

open Matrix Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Curves RH


open scoped Matrix.Norms.Operator

lemma spectrum_poly {A : Type*} [Ring A] [Algebra ℂ A]
    [FiniteDimensional ℂ A] (x : A) (p : ℂ[X]) :
    spectrum ℂ (aeval x p) = (fun z => p.eval z) '' spectrum ℂ x := by
  cases subsingleton_or_nontrivial A
  · have h (y : A) : spectrum ℂ y = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      exact fun _ hy => hy ⟨1, Subsingleton.elim ..⟩
    rw [h, h, Set.image_empty]
  exact spectrum.map_polynomial_aeval_of_nonempty _ _
    (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional _ x)

lemma spectrum_smul {A : Type*} [Ring A] [Algebra ℂ A]
    [FiniteDimensional ℂ A] (c : ℂ) (x : A) :
    spectrum ℂ (c • x) = (fun z => c * z) '' spectrum ℂ x := by
  have h := spectrum_poly x (C c * X)
  rw [map_mul, aeval_X, aeval_C] at h
  simpa [Algebra.smul_def] using h

lemma spectrum_zero {A : Type*} [Ring A] [Algebra ℂ A]
    [FiniteDimensional ℂ A] : spectrum ℂ (0 : A) ⊆ {0} := by
  have h := spectrum_poly (0 : A) 0
  rw [map_zero] at h
  rw [h]
  rintro _ ⟨z, -, rfl⟩
  simp

section

variable {A : Type*} [NormedRing A] [NormedAlgebra ℚ A] [NormedAlgebra ℂ A] [FiniteDimensional ℂ A]

lemma exp_poly (x : A) : ∃ p : ℂ[X], aeval x p = NormedSpace.exp x := by
  change _ ∈ (aeval (R := ℂ) x).range
  exact NormedSpace.exp_mem (s := (aeval (R := ℂ) x).range) (R := ℂ)
    (aeval x).range.toSubmodule.closed_of_finiteDimensional ⟨X, aeval_X _⟩

lemma spectrum_exp (x : A) :
    spectrum ℂ (NormedSpace.exp x) = Complex.exp '' spectrum ℂ x := by
  let : CompleteSpace A := FiniteDimensional.complete ℂ A
  obtain ⟨p,hp⟩ := exp_poly x
  rw [← hp, spectrum_poly]
  refine Set.EqOn.image_eq (fun z hz => ?_)
  obtain ⟨q,hq⟩ := exp_poly (x, z)
  have hx : aeval x q = NormedSpace.exp x := by
    change aeval (AlgHom.fst ℂ A ℂ (x,z)) q = _
    rw [aeval_algHom_apply, hq, NormedSpace.map_exp _ continuous_fst]
    rfl
  have h : (p - q).eval z ∈ spectrum ℂ (aeval x (p - q)) := by
    rw [spectrum_poly]
    exact ⟨z,hz,rfl⟩
  rw [map_sub, hp, hx, sub_self, eval_sub] at h
  rw [sub_eq_zero.mp (spectrum_zero h), ← coe_aeval_eq_eval]
  change aeval (AlgHom.snd ℂ A ℂ (x,z)) q = _
  rw [aeval_algHom_apply, hq, NormedSpace.map_exp _ continuous_snd,
    Complex.exp_eq_exp_ℂ]
  rfl

end

variable {n : Type} [Fintype n] [DecidableEq n]

theorem nil_iff_spectrum (R : Matrix n n ℂ) : IsNilpotent R ↔ spectrum ℂ R ⊆ {0} := by
  constructor
  · rintro ⟨k,hk⟩ z hz
    have h : z^k ∈ spectrum ℂ (aeval R (X ^ k : ℂ[X])) := by
      rw [spectrum_poly]
      exact ⟨z,hz, by simp⟩
    rw [map_pow, aeval_X, hk] at h
    exact eq_zero_of_pow_eq_zero (spectrum_zero h)
  intro h
  have t := (IsAlgClosed.splits _).eq_prod_roots_of_monic R.charpoly_monic
  rw [Multiset.map_congr (g := fun _ => X) rfl (fun z hz => ?_),
    Multiset.map_const', Multiset.prod_replicate] at t
  · have e := R.aeval_self_charpoly
    rw [t, map_pow, aeval_X] at e
    exact ⟨_,e⟩
  · have e : z = 0 := h (Matrix.mem_spectrum_iff_isRoot_charpoly.mpr
      (isRoot_of_mem_roots hz))
    simp [e]

variable {R : Matrix n n ℂ} {M : Matrix n n ℤ} {k : ℤ}

theorem Wind.spectra (h : Wind R M k) :
    spectrum ℂ (M.map (algebraMap ℤ ℂ)) =
      (fun z => Complex.exp ((-((k : ℂ) * tatePeriod)) * z)) '' spectrum ℂ R := by
  ext z
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, h,
    ← Matrix.mem_spectrum_iff_isRoot_charpoly]
  erw [spectrum_exp (-((k : ℂ) * tatePeriod) • R), spectrum_smul, Set.image_image]

/-- Clearing the denominators in the spectrum. -/
def Clears (R : Matrix n n ℂ) (e : ℕ) : Prop :=
  ∀ z ∈ spectrum ℂ R, ∃ a : ℤ, (e : ℂ) * z = a

lemma Clears.nil (h : IsNilpotent R) : Clears R 1 := by
  intro z hz
  obtain rfl : z = 0 := (nil_iff_spectrum _).mp h hz
  exact ⟨0, by simp⟩

theorem Wind.nil (h : Wind R M k) {e : ℕ} (hc : Clears R e) :
    IsNilpotent (M ^ e - 1) := by
  rw [← IsNilpotent.map_iff (f := (algebraMap ℤ ℂ).mapMatrix)
    (Matrix.map_injective (FaithfulSMul.algebraMap_injective ℤ ℂ)), map_sub, map_pow, map_one,
    nil_iff_spectrum]
  have p := spectrum_poly (M.map (algebraMap ℤ ℂ)) (X ^ e - 1)
  rw [map_sub, map_pow, aeval_X, map_one, h.spectra, Set.image_image] at p
  change spectrum ℂ (M.map _ ^ _ - _) ⊆ _
  rw [p]
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨a,ha⟩ := hc z hz
  dsimp only
  rw [Set.mem_singleton_iff, eval_sub, eval_pow, eval_X, eval_one, ← Complex.exp_nat_mul,
    show (e : ℂ) * (-((k : ℂ) * tatePeriod) * z) =
      ((-k * a : ℤ) : ℂ) * tatePeriod by push_cast; rw [← ha]; ring,
    Complex.exp_int_mul, exp_tatePeriod, one_zpow, sub_self]

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
