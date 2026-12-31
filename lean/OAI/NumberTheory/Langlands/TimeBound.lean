module

public import OAI.NumberTheory.Langlands.TimeDefs
public import OAI.NumberTheory.Langlands.FRep.Defs
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Bounded coefficients from eigenvalues at one element
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

open HasTime

variable {G : Type*} [Group G]

namespace HasTime

variable [TopologicalSpace G] [HasTime G]

@[simp] theorem time_pow (g : G) (n : ℕ) : time (g ^ n) = n * time g := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, time_mul, ih, Nat.cast_succ, add_mul, one_mul]

@[simp] theorem time_zpow (g : G) (n : ℤ) : time (g ^ n) = n * time g := by
  cases n with
  | ofNat m => simp
  | negSucc m =>
    rw [zpow_negSucc, time_inv, time_pow, Int.cast_negSucc, Nat.cast_succ, neg_mul]

/-- Powers of any fixed nonzero-time element, together with a compact slice, cover G. -/
theorem cover (g : G) (hg : time g ≠ 0) (a : G) :
    ∃ k : G, time k ∈ Set.Icc 0 |time g| ∧ ∃ n : ℤ, a = k * g ^ n := by
  obtain ⟨m, hm⟩ := (existsUnique_sub_zsmul_mem_Ico (abs_pos.mpr hg) (time a) 0).exists
  rw [zero_add, zsmul_eq_mul] at hm
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (m : ℝ) * |time g| = n * time g := by
    rcases hg.lt_or_gt with h | h
    · exact ⟨-m, by rw [abs_of_neg h, mul_neg, Int.cast_neg, neg_mul]⟩
    · exact ⟨m, by rw [abs_of_pos h]⟩
  refine ⟨a * (g ^ n)⁻¹, ?_, n, (inv_mul_cancel_right a _).symm⟩
  rw [time_mul, time_inv, time_zpow, ← hn]
  exact ⟨hm.1, hm.2.le⟩

end HasTime

namespace FRep

variable {X : FRep ℂ G} {g : G} {z : ℂ} {v : X}

private theorem mem_roots_iff : z ∈ X.roots g ↔ Module.End.HasEigenvalue (X.ρ g) z := by
  rw [roots, charpoly, Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero,
    Module.End.hasEigenvalue_iff_isRoot_charpoly]

private theorem eigen_zpow (hv : Module.End.HasEigenvector (X.ρ g) z v) (n : ℤ) :
    X.ρ (g ^ n) v = z ^ n • v := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, zpow_natCast, map_pow]
    exact hv.pow_apply m
  | negSucc m =>
    have hz : z ≠ 0 := by
      rintro rfl
      apply hv.2
      simpa [← Module.End.mul_apply, ← map_mul] using congr_arg (X.ρ g⁻¹) hv.apply_eq_smul
    let a := g ^ (m + 1)
    have ha : X.ρ a v = z ^ (m + 1) • v := by
      unfold a; rw [map_pow]
      exact hv.pow_apply _
    rw [zpow_negSucc, zpow_negSucc, eq_inv_smul_iff₀ (pow_ne_zero _ hz), ← map_smul, ← ha]
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

/-- For a bounded representation all eigenvalues are on the unit circle. -/
theorem norm_eq_one_of_bounded
    (hb : ∀ (x : X) (f : X →ₗ[ℂ] ℂ), ∃ C : ℝ, ∀ a, ‖f (X.ρ a x)‖ ≤ C)
    (hz : z ∈ X.roots g) : ‖z‖ = 1 := by
  obtain ⟨x, hx⟩ := (mem_roots_iff.mp hz).exists_hasEigenvector
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℂ hx.2
  obtain ⟨C, hC⟩ := hb x f
  have bound (n : ℤ) : ‖z‖ ^ n ≤ C := by
    simpa [eigen_zpow hx, hf] using hC (g ^ n)
  have hn : 0 < ‖z‖ := by
    rw [norm_pos_iff]
    rintro rfl
    apply hx.2
    simpa [← Module.End.mul_apply, ← map_mul] using congr_arg (X.ρ g⁻¹) hx.apply_eq_smul
  by_contra h
  rcases Ne.lt_or_gt h with h | h
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C ((one_lt_inv₀ hn).mpr h)
    exact hn.not_ge (by simpa using bound (-n))
  · obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C h
    exact hn.not_ge (by simpa using bound n)

private def boundedVectors (X : FRep ℂ G) : X.Subrep where
  toSubmodule := {
    carrier := {x : X | ∀ (f : X →ₗ[ℂ] ℂ), ∃ C : ℝ, ∀ a, ‖f (X.ρ a x)‖ ≤ C}
    zero_mem' := fun _ => ⟨0, by simp⟩
    add_mem' := by
      intro x y hx hy f
      obtain ⟨C, hC⟩ := hx f
      obtain ⟨D, hD⟩ := hy f
      refine ⟨C + D, fun a => ?_⟩
      rw [map_add, map_add]
      exact (norm_add_le _ _).trans (add_le_add (hC a) (hD a))
    smul_mem' := by
      intro c x hx f
      obtain ⟨C, hC⟩ := hx f
      refine ⟨‖c‖ * C, fun a => ?_⟩
      rw [map_smul, map_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left (hC a) (norm_nonneg _) }
  apply_mem_toSubmodule := by
    intro h x hx f
    obtain ⟨C, hC⟩ := hx f
    refine ⟨C, fun a => ?_⟩
    rw [← Module.End.mul_apply, ← map_mul]
    exact hC _

variable [TopologicalSpace G] [HasTime G]

private theorem bounded_of_eigenvector (hc : X.IsContinuous) (hg : time g ≠ 0)
    (hv : Module.End.HasEigenvector (X.ρ g) z v) (hz : ‖z‖ = 1) :
    v ∈ boundedVectors X := by
  intro f
  obtain ⟨C, hC⟩ := ((compact_time 0 |time g|).image (hc v f).norm).bddAbove
  refine ⟨C, fun a => ?_⟩
  obtain ⟨k, hk, n, rfl⟩ := cover g hg a
  rw [map_mul, Module.End.mul_apply, eigen_zpow hv, map_smul, map_smul, norm_smul, norm_zpow,
    hz, one_zpow, one_mul]
  exact hC ⟨k, hk, rfl⟩

/-- Boundedness criterion for a simple continuous representation: it suffices to have one
unit-norm eigenvalue at one nonzero-time element. -/
theorem Simple.bounded (hs : X.Simple) (hc : X.IsContinuous) (hg : time g ≠ 0)
    (h : z ∈ X.roots g) (hz : ‖z‖ = 1) (x : X) (f : X →ₗ[ℂ] ℂ) :
    ∃ C : ℝ, ∀ a, ‖f (X.ρ a x)‖ ≤ C := by
  obtain ⟨v, hv⟩ := (mem_roots_iff.mp h).exists_hasEigenvector
  rcases hs.eq_bot_or_top (boundedVectors X) with e | e
  · have := bounded_of_eigenvector hc hg hv hz
    rw [e, Subrepresentation.mem_bot] at this
    exact (hv.2 this).elim
  · have hx : x ∈ boundedVectors X := by rw [e]; exact Set.mem_univ x
    exact hx f

/-- Boundedness criterion for a semisimple continuous representation, using the eigenvalues
at one nonzero-time element. -/
theorem Semisimple.bounded (hs : X.Semisimple) (hc : X.IsContinuous) (hg : time g ≠ 0)
    (h : ∀ z ∈ X.roots g, ‖z‖ = 1) (x : X) (f : X →ₗ[ℂ] ℂ) :
    ∃ C : ℝ, ∀ a, ‖f (X.ρ a x)‖ ≤ C := by
  suffices boundedVectors X = ⊤ by
    have hx : x ∈ boundedVectors X := by rw [this]; exact Set.mem_univ x
    exact hx f
  obtain ⟨S, hS⟩ := hs.exists_isCompl (boundedVectors X)
  suffices S = ⊥ by simpa [this] using hS.sup_eq_top
  by_contra hn
  have : Nontrivial (X.sub S) :=
    (X.sub S).dim_pos_iff.mp (Nat.pos_of_ne_zero fun h0 => hn (by simpa using h0))
  obtain ⟨z, hz⟩ := Module.End.exists_eigenvalue ((X.sub S).ρ g)
  obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
  have hv' : Module.End.HasEigenvector (X.ρ g) z v.val :=
    ⟨Module.End.mem_eigenspace_iff.mpr (congr_arg (fun w : X.sub S => w.val) hv.apply_eq_smul),
      fun h0 => hv.2 (Subtype.ext h0)⟩
  have hz' := mem_roots_iff.mpr (Module.End.hasEigenvalue_of_hasEigenvector hv')
  have : v.val ∈ boundedVectors X ⊓ S := Subrepresentation.mem_inf.mpr
    ⟨bounded_of_eigenvector hc hg hv' (h z hz'), v.property⟩
  rw [hS.inf_eq_bot, Subrepresentation.mem_bot] at this
  exact hv'.2 this

end FRep
end OAI.NumberTheory.Langlands
