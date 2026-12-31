module

public import OAI.NumberTheory.Langlands.SatakeEq.Newton
import OAI.NumberTheory.Langlands.SatakeEq.Action
import Mathlib.Algebra.MonoidAlgebra.Basic
import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic

/-! P5 lem:allpowers: positive and negative powers. -/

@[expose] public noncomputable section

open Polynomial

namespace OAI.NumberTheory.Langlands.SatakeEq

open Extensions

variable {n : ℕ} {Z M : Type*} [Group Z] [AddCommGroup M] [Module ℂ M]

theorem recurrence (s : Multiset ℂ) (hc : s.card = n) (hz : 0 ∉ s)
    (ρ : (Fin n → Z) →* Module.End ℂ M) (x : M) (f : Z)
    (h : ∀ k ∈ firstPowers n,
      ∑ i, ρ (Pi.mulSingle i (f ^ k)) x = s.zpowerSum k • x) :
    (∀ i, aeval (ρ (Pi.mulSingle i f)) (poly s) x = 0) ∧
    (∀ k : ℤ, ∑ i, ρ (Pi.mulSingle i (f ^ k)) x = s.zpowerSum k • x) := by
  let g : (Fin n → Multiplicative ℤ) →* (Fin n → Z) :=
    { toFun a i := zpowersHom Z f (a i)
      map_one' := funext fun _ ↦ map_one _
      map_mul' a b := funext fun _ ↦ map_mul _ _ _ }
  let b (i : Fin n) : Fin n → Multiplicative ℤ := Pi.mulSingle i (.ofAdd 1)
  have gb (i : Fin n) : g (b i) = Pi.mulSingle i f := by
    funext j
    change f ^ (b i j).toAdd = _
    by_cases hj : j = i
    · subst j; simp [b]
    · simp [b, hj]
  let r := MonoidAlgebra.lift ℂ _ _ (ρ.comp g)
  let u i := (MonoidAlgebra.of ℂ _).toHomUnits (b i)
  have eq (i) (k : ℤ) :
      r (Units.val (u i ^ k)) = ρ (Pi.mulSingle i (f ^ k)) := by
    dsimp only [u]
    rw [← map_zpow]
    change MonoidAlgebra.lift _ _ _ (ρ.comp g) (MonoidAlgebra.of ℂ _ _) = _
    rw [MonoidAlgebra.lift_of, MonoidHom.comp_apply, map_zpow, gb, Pi.mulSingle_zpow]
  have eq1 (i) : r (u i) = ρ (Pi.mulSingle i f) := by
    simpa only [zpow_one] using eq i 1
  simp only [← eq1, ← eq]
  apply action_recurrence _ _ _ _ hc hz
  intro k hk hle
  have H := h k (show (k : ℤ) ∈ Set.Icc 1 (n : ℤ) from ⟨by omega, by omega⟩)
  simp only [← eq] at H
  simpa only [zpow_natCast, Units.val_pow_eq_pow_val, Multiset.zpowerSum_natCast] using H

/-- Right regular action on functions. -/
def right : (Fin n → Z) →* Module.End ℂ ((Fin n → Z) → ℂ) where
  toFun g :=
    { toFun m x := m (x * g)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  map_one' := by
    ext m x
    change m (x * 1) = m x
    rw [mul_one]
  map_mul' g h := by
    ext m x
    change m (x * (g * h)) = m (x * g * h)
    rw [mul_assoc]

variable {m : (Fin n → Z) → ℂ} {f : Z} {s : Multiset ℂ}

theorem SolvesAt.allPowers (h : SolvesAt (firstPowers n) s m f)
    (hc : s.card = n) (hz : 0 ∉ s) :
    (∀ i, aeval (right (Pi.mulSingle i f)) (poly s) m = 0) ∧ SolvesAt Set.univ s m f := by
  obtain ⟨a, b⟩ := recurrence s hc hz right m f fun k hk ↦ funext fun g ↦ by
    rw [Finset.sum_apply]
    exact h k hk g
  exact ⟨a, fun k _ g ↦ by have t := congrFun (b k) g; rw [Finset.sum_apply] at t; exact t⟩

end OAI.NumberTheory.Langlands.SatakeEq
