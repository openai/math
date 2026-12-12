module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Coordinates
import OAI.Analysis.Nash.AlgebraicBranch

/-!
# Specializing the root equations

This builds on the proof of the return bounds. For the separability at
good points we use the adjugate identity as also used by
Mathlib in `isUnit_resultant_iff_isCoprime`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds

variable {σ R S : Type} [CommRing R] [CommRing S]

open MvPolynomial

lemma map_int_aeval (φ : R →+* S) (A : σ → R) (P : MvPolynomial σ ℤ) :
    φ (aeval A P) = aeval (φ ∘ A) P := by
  rw [map_aeval]
  rw [Subsingleton.elim (φ.comp (algebraMap ℤ R)) (algebraMap ℤ S)]
  rfl

namespace Equations

variable {ι : Type} {idx : σ → ι} (e : Equations idx) (i : ι)

def poly (A : σ → R) : Polynomial R :=
  (e.univar i).map (aeval A).toRingHom

lemma eval_poly (A : σ → R) (t : R) : (e.poly i A).eval t = e.value i A t := by
  rw [poly, Polynomial.eval_map]
  exact OAI.Analysis.Nash.IsAlgGerm.eval₂_option A t (e.P i)

lemma map_poly (A : σ → R) (φ : R →+* S) :
    (e.poly i A).map φ = e.poly i (φ ∘ A) := by
  rw [poly, poly, Polynomial.map_map]
  congr 1
  exact RingHom.ext fun P => map_int_aeval φ A P

lemma map_value (A : σ → R) (t : R) (φ : R →+* S) :
    φ (e.value i A t) = e.value i (φ ∘ A) (φ t) := by
  rw [value, map_int_aeval, value]
  congr 2
  ext (_|j) <;> rfl

lemma value_selected (A : σ → R) (j : σ) (t : R) :
    e.value (idx j) A t = t - A j := by
  simp [value, e.selected]

variable [Fintype ι] {e} {A : σ → R} {b : ι → R}

lemma Good.map (h : e.Good A) (φ : R →+* S) : e.Good (φ ∘ A) := by
  rw [Good, ← map_int_aeval]
  exact IsUnit.map φ h

lemma Solves.map (h : e.Solves A b) (φ : R →+* S) :
    e.Solves (φ ∘ A) (φ ∘ b) where
  good := h.good.map φ
  value j := by rw [Function.comp_apply, ← map_value, h.value, map_zero]

lemma Solves.coord (h : e.Solves A b) : b ∘ idx = A := by
  funext j
  have := h.value (idx j)
  rwa [value_selected, sub_eq_zero] at this

lemma good_iff : e.Good A ↔
    ∀ j, IsUnit (aeval A (e.lead j)) ∧ IsUnit (aeval A (e.res j)) := by
  simp [Good,D]

lemma Good.lead (h : e.Good A) : IsUnit (aeval A (e.lead i)) := (good_iff.mp h i).1
lemma Good.res (h : e.Good A) : IsUnit (aeval A (e.res i)) := (good_iff.mp h i).2

lemma Good.natDegree [Nontrivial R] (h : e.Good A) :
    (e.poly i A).natDegree = e.deg i := by
  apply Polynomial.natDegree_map_of_leadingCoeff_ne_zero
  exact (h.lead i).ne_zero

lemma Good.leadingCoeff (h : e.Good A) : IsUnit (e.poly i A).leadingCoeff := by
  nontriviality R
  rw [poly, Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero]
  · exact h.lead i
  · exact (h.lead i).ne_zero

lemma Good.poly_ne [Nontrivial R] (h : e.Good A) : e.poly i A ≠ 0 := by
  exact Polynomial.leadingCoeff_ne_zero.mp (h.leadingCoeff i).ne_zero

lemma Good.separable (h : e.Good A) : (e.poly i A).Separable := by
  let p := e.poly i A
  let d := Polynomial.derivative p
  change IsCoprime p d
  have aux {f g : Polynomial R} (hu : IsUnit (p * f + d * g)) :
      IsCoprime p d := by
    obtain ⟨a,ha⟩ := hu.exists_left_inv
    refine ⟨a * f, a * g, ?_⟩
    rw [mul_assoc, mul_assoc a g, mul_comm f, mul_comm g, ← mul_add, ha]
  by_cases h0 : p.natDegree = 0
  · refine aux (f := 1) (g := 0) ?_
    rw [mul_one, mul_zero, add_zero, Polynomial.eq_C_of_natDegree_eq_zero h0]
    apply IsUnit.map
    rw [← h0]
    exact h.leadingCoeff i
  have hdp : p.natDegree ≤ (e.univar i).natDegree := Polynomial.natDegree_map_le
  have hd : d = (Polynomial.derivative (e.univar i)).map (aeval A).toRingHom :=
    Polynomial.derivative_map ..
  have hdd : d.natDegree ≤ (Polynomial.derivative (e.univar i)).natDegree := by
    rw [hd]
    exact Polynomial.natDegree_map_le
  obtain ⟨f,g,_,_,eq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant p d hdp hdd (by omega)
  refine aux (f := f) (g := g) ?_
  rw [eq, hd]
  dsimp only [p,poly]
  rw [Polynomial.resultant_map_map]
  exact IsUnit.map _ (h.res i)

end Equations

end OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds
