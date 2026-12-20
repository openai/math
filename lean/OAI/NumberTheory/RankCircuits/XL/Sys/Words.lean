module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Pulse
public import OAI.NumberTheory.RankCircuits.XL.Sys.Wave
public import Mathlib.Algebra.FreeAlgebra

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Module

variable {G R M : Type} [CommRing R] [AddCommGroup M] [Module R M]

lemma word_move {f : G → End R M} {S : Submodule R M}
    (hf : ∀ g, ∀ x ∈ S, f g x ∈ S) (P : FreeAlgebra R G) :
    ∀ x ∈ S, FreeAlgebra.lift R f P x ∈ S := by
  induction P with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact fun _ hx => S.smul_mem _ hx
  | grade1 g => rw [FreeAlgebra.lift_ι_apply]; exact hf _
  | mul a b ha hb =>
    rw [map_mul]
    exact fun _ hx => ha _ (hb _ hx)
  | add a b ha hb =>
    rw [map_add]
    exact fun _ hx => S.add_mem (ha _ hx) (hb _ hx)

attribute [local instance] Wave.deck Wave.tower

lemma word_wave {L : Type} [Field L] [Algebra R L] {f : G → End R M}
    {a : G → L} {x : Wave R L M}
    (he : ∀ g, Wave.act L (f g) x = a g • x) (P : FreeAlgebra R G) :
    Wave.act L (FreeAlgebra.lift R f P) x = FreeAlgebra.lift R a P • x := by
  induction P with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, algebraMap_smul,
      Algebra.algebraMap_eq_smul_one]
    rfl
  | grade1 g => rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, he]
  | mul v w hv hw =>
    rw [map_mul, map_mul, End.mul_apply, hw, map_smul, hv,
      smul_smul, mul_comm, map_mul]
  | add v w hv hw =>
    rw [map_add, map_add, LinearMap.add_apply, hv, hw, map_add, add_smul]

lemma Ringing.words [Group G] {U : G →* End R M} {χ : G →* R}
    (h : Ringing U χ) (two : IsUnit (2 : R))
    {D : Type} [AddCommGroup D] [Module R D] (L : End R M →ₗ[R] D) (z : D)
    {t : G → R} (tone : t 1 = 2)
    (tmul : ∀ g k, t g * t k = t (g*k) + χ k * t (g*k⁻¹))
    (ht : ∀ g, L (pulse U χ g) = t g • z) (P : FreeAlgebra R G) :
    L (FreeAlgebra.lift R (pulse U χ) P) = FreeAlgebra.lift R t P • z := by

  let Holds (v : End R M) (b : R) := ∀ g, L (v * pulse U χ g) = (b * t g) • z
  have extend {v b} (hv : Holds v b) :
      Holds (v * FreeAlgebra.lift R (pulse U χ) P) (b * FreeAlgebra.lift R t P) := by
    induction P generalizing v b with
    | grade0 r =>
      intro g
      rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_self_apply,
        Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, map_smul, hv]
      rw [smul_smul, ← mul_assoc, mul_comm r b]
    | grade1 k =>
      intro g
      rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, mul_assoc,
        h.mul, mul_add, map_add, mul_smul_comm, map_smul, hv, hv]
      rw [smul_smul, mul_left_comm (χ g) b, ← add_smul,
        ← mul_add, ← tmul, mul_assoc]
    | mul P Q hP hQ =>
      rw [map_mul, map_mul, ← mul_assoc, ← mul_assoc]
      exact hQ (hP hv)
    | add P Q hP hQ =>
      intro g
      rw [map_add, mul_add, add_mul, map_add, hP hv, hQ hv]
      rw [map_add, mul_add, add_mul, add_smul]
  have hi : Holds 1 1 := fun g => by rw [one_mul, one_mul, ht]
  have e := extend hi 1
  rw [one_mul, one_mul, tone, pulse_one, mul_add, mul_one, map_add,
    mul_comm, mul_smul] at e
  exact two.smul_left_cancel.mp (by rw [two_smul R]; exact e)
