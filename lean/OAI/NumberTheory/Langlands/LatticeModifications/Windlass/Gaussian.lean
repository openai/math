module

public import OAI.NumberTheory.Langlands.LatticeModifications.Windlass.Tilt
public import Mathlib.RingTheory.LocalRing.Basic

/-!
# Characters of the divided edge group

When one splits, characters over a local base are determined
by diagonal values; Gaussian elimination synchronizing both ends.
No regularity assumption on the tag.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Windlass

open Step Step.Edge Gauge _root_.Matrix

variable {n : ℕ} {E A : Type} [CommRing A] {s : Step n E} {t : A}
  {z : E × Fin n} {x y : s.Edge t}

def Fixed (z : E × Fin n) (x : s.Edge t) : Prop :=
  ∀ b j, either b x z.1 j z.2 = if j = z.2 then 1 else 0

lemma Fixed.mul (hx : Fixed z x) (hy : Fixed z y) : Fixed z (x * y) := by
  intro b j
  simp [Pi.mul_apply, mul_apply, hy b, hx b]

lemma fixed_inv_mul (h : ∀ b j, either b x z.1 j z.2 = either b y z.1 j z.2) :
    Fixed z (x⁻¹ * y) := by
  intro b j
  have : either b (x⁻¹ * x) z.1 j z.2 = if j = z.2 then 1 else 0 := by
    simp [one_apply]
  simpa only [map_mul, Pi.mul_apply, mul_apply, h] using this

lemma Fixed.inv (hx : Fixed z x) : Fixed z (x⁻¹) := by
  rw [← mul_one (x⁻¹)]
  apply fixed_inv_mul
  intro b j; simp [hx b j, one_apply]

variable [DecidableEq E]

lemma fixed_screw {e i} (h : z ≠ (e,i)) (u : Aˣ) :
    Fixed z (screw s t e i u) := by
  intro b j
  rw [either_screw, diagonal_apply]
  by_cases hj : j = z.2
  · subst j
    have h' : ¬ (z.1 = e ∧ z.2 = i) := fun q => h (Prod.ext q.1 q.2)
    simp only [ite_eq_right h', ite_eq_left]
  · simp [hj]

lemma fixed_tilt {e i} (h : z ≠ (e,i)) (x : s.Edge t) :
    Fixed z (tilt e i x) := by
  intro b j
  rw [either_tilt, ite_eq_right (show ¬ (z.1 = e ∧ j ≠ i ∧ z.2 = i) from
    fun h' => h (Prod.ext h'.1 h'.2.2)), add_zero]

variable [IsLocalRing A]
  {H : Type} [CommGroup H] (χ : s.Edge t →* H)

private lemma add_good {a b : A} (ha : ¬ IsUnit a) (hb : IsUnit b) :
    IsUnit (a + b) :=
  (IsLocalRing.isUnit_or_isUnit_of_isUnit_add
    (show IsUnit (-a + (a + b)) by simpa using hb)).resolve_left
      (fun h => ha (by simpa using h.neg))

private lemma pivot (splitOne : SplitsOne A) (e : E) (i : Fin n) (x : s.Edge t) :
    ∃ y : s.Edge t, χ y = χ x ∧ (∀ z, Fixed z x → Fixed z y) ∧
      IsUnit (matrix (src y) e i i) := by
  by_cases hx : IsUnit (matrix (src x) e i i)
  · exact ⟨x, rfl, fun _ => id, hx⟩
  have hu : IsUnit (∑ j, matrix (src (x⁻¹)) e i j * matrix (src x) e j i) := by
    rw [← mul_apply, ← Pi.mul_apply, ← map_mul, ← map_mul]
    simp
  obtain ⟨j, -, hj⟩ := IsLocalRing.exists_of_isUnit_sum hu
  have hij : i ≠ j := by
    rintro rfl
    exact hx (isUnit_of_mul_isUnit_right hj)
  refine ⟨tilt e j x⁻¹ * x, ?_, ?_, ?_⟩
  · rw [map_mul, tilt_trivial _ _ _ splitOne, one_mul]
  · intro z hz
    have hne : z ≠ (e,j) := by
      rintro rfl
      have hz' : matrix (src (x⁻¹)) e i j = 0 :=
        (hz.inv false i).trans (ite_eq_right hij)
      rw [hz', zero_mul] at hj
      exact not_isUnit_zero hj
    exact (fixed_tilt hne _).mul hz
  · rw [map_mul, map_mul, src_tilt, add_mul, one_mul, Pi.add_apply, Matrix.add_apply,
      barb_mul]
    apply add_good hx
    simpa [barb, hij] using hj

lemma clear_column (splitOne : SplitsOne A) (e : E) (i : Fin n) (x : s.Edge t)
    (hs : ∀ u, χ (screw s t e i u) = 1) :
    ∃ y : s.Edge t, χ y = χ x ∧ Fixed (e,i) y ∧
      (∀ z, z ≠ (e,i) → Fixed z x → Fixed z y) := by
  obtain ⟨x₁, hx₁, hf, hp⟩ := pivot χ splitOne e i x
  let g := screw s t e i hp.unit⁻¹ * x₁
  refine ⟨(tilt e i g)⁻¹ * g, ?_, ?_, ?_⟩
  · rw [map_mul, map_inv, tilt_trivial _ _ _ splitOne, inv_one, one_mul]
    rw [show g = _ * x₁ from rfl, map_mul, hs, one_mul, hx₁]
  · have h : matrix (src g) e i i = 1 := by
      dsimp only [g]
      rw [map_mul, map_mul, src_screw, Pi.mul_apply, matrix_peg,
        diagonal_mul, ite_eq_left ⟨rfl, rfl⟩]
      exact hp.unit.inv_mul
    apply fixed_inv_mul
    rintro b j
    by_cases hj : j = i
    · rw [either_tilt]; simp [hj, either_pivot, h]
    · simp [hj, either_tilt]
  · intro z hz h
    exact (fixed_tilt hz g).inv.mul ((fixed_screw hz _).mul (hf z h))

variable [Fintype E]

theorem character_trivial (splitOne : SplitsOne A)
    (hs : ∀ e i u, χ (screw s t e i u) = 1) (x : s.Edge t) :
    χ x = 1 := by
  have aux (T : Finset (E × Fin n)) :
      ∃ y, χ y = χ x ∧ (∀ z ∈ T, Fixed z y) := by
    induction T using Finset.induction with
    | empty => exact ⟨x, rfl, by simp⟩
    | @insert a T _ ih =>
      obtain ⟨e,i⟩ := a
      obtain ⟨y, hy, hf⟩ := ih
      obtain ⟨z, hz, hf₁, hf₂⟩ := clear_column χ splitOne e i y (hs e i)
      refine ⟨z, hz.trans hy, ?_⟩
      intro b hb
      by_cases h : b = (e,i)
      · subst b; exact hf₁
      exact hf₂ b h (hf b ((Finset.mem_insert.mp hb).resolve_left h))
  obtain ⟨y, hy, hf⟩ := aux Finset.univ
  have both (b) : either b y = either b (1 : s.Edge t) := by
    rw [map_one]
    ext e i j
    exact hf (e,j) (Finset.mem_univ _) b i
  have h : y = 1 := Edge.ext (matrix_injective (both false)) (matrix_injective (both true))
  rw [← hy, h, map_one]

theorem character_unique (splitOne : SplitsOne A) (ψ : s.Edge t →* H)
    (hs : ∀ e i u, χ (screw s t e i u) = ψ (screw s t e i u)) :
    χ = ψ := by
  ext x
  apply div_eq_one.mp
  exact character_trivial (χ / ψ) splitOne (fun e i u => div_eq_one.mpr (hs e i u)) x

end OAI.NumberTheory.Langlands.LatticeModifications.Windlass
