module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Dyad
public import OAI.Probability.Langlands.Cov.Row
public import OAI.NumberTheory.Langlands.BlochKato.Cal.Readings

/-!
# Rank-one row/column readings
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Vent

open Probe BlochKato.Cal Probability.Langlands.Cov _root_.Matrix

variable {m : Type} [Fintype m] (n : Type) [Unique n] [Fintype n]
    {R : Type} [CommRing R]

omit [Fintype n] in
lemma single_one [DecidableEq n] {x y : m → R} (h : x ⬝ᵥ y = 1) :
    replicateRow n x * replicateCol n y = 1 := by
  ext a b
  obtain rfl := Subsingleton.elim a b
  rw [Matrix.one_apply_eq]
  exact h

lemma single_on {x y : m → R} {c : R} (hc : IsUnit c) (h : x ⬝ᵥ y = 1) :
    On (replicateRow n (c • x)) := by
  classical
  obtain ⟨u, rfl⟩ := hc
  apply On.of_right (replicateCol n ((↑u⁻¹ : R) • y))
  exact single_one n (by simp [h])

lemma single_into {x y : m → R} {c : R} (hc : IsUnit c) (h : x ⬝ᵥ y = 1) :
    Into (replicateCol n (c • y)) := by
  classical
  obtain ⟨u, rfl⟩ := hc
  apply Into.of_left (replicateRow n ((↑u⁻¹ : R) • x))
  exact single_one n (by simp [h])

omit [Unique n] [Fintype n] in
lemma single_zero {x y : m → R} (c d : R) (h : x ⬝ᵥ y = 0) :
    replicateRow n (c • x) * replicateCol n (d • y) = 0 := by
  ext a b
  change (c • x) ⬝ᵥ (d • y) = 0
  simp [h]

variable {x : m → ℂ} {c : ℂ}

lemma single_proj (hc : c ≠ 0) (hx : star x ⬝ᵥ x = 1) :
    proj (replicateRow n (c • star x)) = dyad x := by
  classical
  let A := replicateRow n (c • star x)
  let B := replicateCol n (c⁻¹ • x)
  have e : (dyad x).val = B * A := by
    ext i j
    simp [A, B, Matrix.mul_apply, dyad_val]
    field_simp
    rfl
  have f : A * B = 1 := single_one n (by simp [hx, hc])
  symm
  refine RowProj.eq_proj ⟨?_, B, e⟩
  change A * _ = A
  rw [e, ← Matrix.mul_assoc, f, Matrix.one_mul]

lemma single_proj_col (hc : c ≠ 0) (hx : star x ⬝ᵥ x = 1) :
    proj (replicateCol n (c • x))ᴴ = dyad x := by
  have e : (replicateCol n (c • x))ᴴ = replicateRow n (star c • star x) := by
    ext
    simp
  rw [e, single_proj n (by simpa) hx]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Vent
