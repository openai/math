module

public import OAI.NumberTheory.RankCircuits.XL.Auto.Divs
public import Mathlib.Algebra.Module.Injective

/-!
# Injective cogenerator
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto


open Nat (Primes)
open Filter
open scoped Topology


lemma baer_of_divisible {R M : Type*} [Ring R] [IsPrincipalIdealRing R]
    [AddCommGroup M] [Module R M]
    (h : ∀ a : R, a ≠ 0 → ∀ x : M, ∃ y, a • y = x) :
    Module.Baer R M := by
  intro I f
  obtain ⟨a,e⟩ := Submodule.IsPrincipal.principal I
  have ha : a ∈ I := by rw [e]; exact Submodule.mem_span_singleton_self a
  have : ∃ y, a • y = f (⟨a,ha⟩ : I) := by
    rcases eq_or_ne a 0 with rfl|hn
    · exact ⟨0, (smul_zero _).trans (map_zero f).symm⟩
    exact h a hn _
  obtain ⟨y,hy⟩ := this
  refine ⟨LinearMap.toSpanSingleton R M y, fun x hx => ?_⟩
  obtain ⟨b,rfl⟩ := Submodule.mem_span_singleton.mp (e.le hx)
  rw [LinearMap.toSpanSingleton_apply, smul_assoc, hy, ← map_smul]
  rfl

namespace Divs

variable (p : Primes)

instance : Module.Injective ℤ_[p] (Divs p) :=
  (baer_of_divisible (divisible p)).injective

instance : Module.Injective ℤ (Divs p) :=
  (baer_of_divisible fun (a : ℤ) h (x : Divs p) => by
    simpa only [Int.cast_smul_eq_zsmul] using divisible p (a : ℤ_[p]) (by exact_mod_cast h) x).injective

variable {X Y : Type*} [AddCommGroup X] [Module ℤ_[p] X]
  [AddCommGroup Y] [Module ℤ_[p] Y]

lemma extend (f : X →ₗ[ℤ_[p]] Y) (g : X →ₗ[ℤ_[p]] Divs p)
    (h : ∀ x, f x = 0 → g x = 0) :
    ∃ w : Y →ₗ[ℤ_[p]] Divs p, ∀ x, w (f x) = g x := by
  obtain ⟨w,hw⟩ := Module.Injective.extension_property ℤ_[p] (Divs p)
    (X ⧸ LinearMap.ker f) Y
    ((LinearMap.range f).subtype.comp f.quotKerEquivRange.toLinearMap)
    (Subtype.val_injective.comp f.quotKerEquivRange.injective)
    ((LinearMap.ker f).liftQ g fun x hx => h x hx)
  exact ⟨w, fun x => DFunLike.congr_fun hw ((LinearMap.ker f).mkQ x)⟩

lemma extend_single (x : X) (b : Divs p)
    (h : ∀ a : ℤ_[p], a • x = 0 → a • b = 0) :
    ∃ w : X →ₗ[ℤ_[p]] Divs p, w x = b := by
  obtain ⟨w,hw⟩ := extend p (LinearMap.toSpanSingleton _ _ x)
    (LinearMap.toSpanSingleton _ _ b) h
  exact ⟨w, by simpa [LinearMap.toSpanSingleton_apply] using hw 1⟩

lemma cogenerates (x : X)
    (h : ∀ w : X →ₗ[ℤ_[p]] Divs p, w x = 0) :
    x = 0 := by
  by_contra hx
  have d (a : ℤ_[p]) (h : a • x = 0) : a • coin p 1 = 0 := by
    rw [smul_coin_eq_zero, residue_eq_zero_iff, pow_one, ← padic_not_isUnit]
    intro u
    exact hx (u.smul_eq_zero.mp h)
  obtain ⟨w,hw⟩ := extend_single p x _ d
  exact coin_one_ne_zero p (hw.symm.trans (h w))

lemma mem (M : Submodule ℤ_[p] X) (x : X)
    (h : ∀ w : X →ₗ[ℤ_[p]] Divs p, (∀ y ∈ M, w y = 0) → w x = 0) :
    x ∈ M := by
  rw [← Submodule.Quotient.mk_eq_zero]
  exact cogenerates p _ fun w => h (w.comp M.mkQ) fun y hy => by
    rw [← Submodule.Quotient.mk_eq_zero] at hy
    simp [hy]

lemma surjective (f : X →ₗ[ℤ_[p]] Y)
    (h : ∀ w : Y →ₗ[ℤ_[p]] Divs p, (∀ x, w (f x) = 0) → ∀ y, w y = 0) :
    Function.Surjective f :=
  fun y => mem p (LinearMap.range f) y (fun w hw => h w (fun x => hw _ ⟨x,rfl⟩) y)

end Divs

end OAI.NumberTheory.RankCircuits.XL.Auto
